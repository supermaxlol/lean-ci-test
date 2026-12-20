import PathUniquenessGeneral

/-!
# Stage 398: nondegeneracy of the no-issuance fixed point

Gap B (issuance with heterogeneous patience), step (i) of the small-issuance argument
(NOTES finding 52). At the unique fixed point `ρ` of the stage-364 system with no issuance,
the linearised fixed-point equation has only the zero solution (with `X 0 = 0`).

`dG` is the directional derivative of `G` at `ρ` in direction `X` (computed by hand: `Tc` is
linear in `ρ`, and `d(T/Y) = dT/Y − T·dY/Y²`). The fixed-point equation `ρ_t^p = G_t(ρ)`,
`p = 1/κ`, linearises to `p ρ_t^{p−1} X_t = dG_t(X)`; we state it multiplied by `ρ_t`.

Method: the derivative obeys the same backward recursion as the secant difference of
Stage 397, `dG_t = W_t X_t + ρ_t u_t + dG_{t+1}` with `u_t = Σ_h −(π_h/Y_h²) D(b_h) b_h^t`,
and `sign(dG_t − W_t X_t) = sign X_t` strictly because `W_t ρ_t ≤ ρ_t^p < p ρ_t^p`.
So `core_general` applies.

Not in this file: that `dG` is the Fréchet derivative (stated as a definition here), the
implicit-function step, and the compactness step. Those complete finding 52 on paper only.
-/

open Finset PathUniquenessNoIssuance PathUniquenessTwoClass Laguerre PathUniquenessGeneral

namespace LinearNondegenerate

variable {H : Type*} [Fintype H]

/-- The linearisation of `G` at `ρ` in direction `X`. -/
noncomputable def dG (N : ℕ) (π b : H → ℝ) (ρ X : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ h, π h * (Tc N (fun k => b h ^ k) X t / Tc N (fun k => b h ^ k) ρ 0
    - Tc N (fun k => b h ^ k) ρ t * Tc N (fun k => b h ^ k) X 0
        / Tc N (fun k => b h ^ k) ρ 0 ^ 2)

/-- **Stage 398.** The linearised no-issuance system is nonsingular: any direction
`X` with `X 0 = 0` solving `p ρ_t^p X_t = ρ_t · dG_t(X)` for `1 ≤ t ≤ N` is zero. -/
theorem lin_kernel_zero (N : ℕ) (π b : H → ℝ) (hbpos : ∀ h, 0 < b h) (hπ : ∀ h, 0 ≤ π h)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ρ : ℕ → ℝ) (hf : IsFix N π (fun h k => b h ^ k) κ ρ)
    (X : ℕ → ℝ) (hX0 : X 0 = 0)
    (hlin : ∀ t, 1 ≤ t → t ≤ N → κ⁻¹ * ρ t ^ κ⁻¹ * X t = ρ t * dG N π b ρ X t) :
    ∀ t ≤ N, X t = 0 := by
  classical
  obtain ⟨_, hρ, hfix⟩ := hf
  have hc : ∀ h k, 0 ≤ (fun h k => b h ^ k) h k := fun h k => pow_nonneg (hbpos h).le k
  have hc0 : ∀ h, 0 < (fun h (k : ℕ) => b h ^ k) h 0 := fun h => by simp
  obtain ⟨Y, hYd⟩ : ∃ Y : H → ℝ, Y = fun h => Tc N (fun k => b h ^ k) ρ 0 := ⟨_, rfl⟩
  have hY : ∀ h, 0 < Y h := fun h => by rw [hYd]; exact Tc_pos (hc h) (hc0 h) ρ hρ
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → ℝ, W = fun t => ∑ h, π h / Y h * b h ^ t := ⟨_, rfl⟩
  set p := κ⁻¹ with hpd
  have hp : 1 < p := (one_lt_inv₀ hκ0).mpr hκ1
  have hP : ∀ t, 1 ≤ t → t ≤ N → ρ t ^ p = G N π (fun h k => b h ^ k) ρ t := by
    intro t h1 h2
    rw [hfix t h1 h2]
    exact Real.rpow_rpow_inv (G_nonneg hπ hc ρ hρ t) hκ0.ne'
  have hG1 : ∀ t ≤ N, G N π (fun h k => b h ^ k) ρ t
      = W t * ρ t + G N π (fun h k => b h ^ k) ρ (t + 1) := by
    intro t ht
    unfold G
    rw [hWd, hYd]
    simp only
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [Tc_step N _ ρ ht]
    ring
  have hw : ∀ t, 1 ≤ t → t ≤ N → W t * ρ t ≤ ρ t ^ p := by
    intro t h1 h2
    rw [hP t h1 h2, hG1 t h2]
    linarith [G_nonneg hπ hc ρ hρ (t + 1)]
  set D : ℝ → ℝ := fun β => ∑ k ∈ range (N + 1), β ^ k * X k with hD
  have hDT : ∀ h, Tc N (fun k => b h ^ k) X 0 = D (b h) := by
    intro h
    simp only [hD, Tc, range_eq_Ico]
  set q : H → ℝ := fun h => π h / Y h ^ 2 with hq
  have hqnn : ∀ h, 0 ≤ q h := fun h => div_nonneg (hπ h) (pow_nonneg (hY h).le 2)
  set E : ℕ → ℝ := fun t => dG N π b ρ X t with hE
  set u : ℕ → ℝ := fun t => ∑ h, -(q h * D (b h)) * b h ^ t with hu
  have hstep : ∀ t ≤ N, E t = W t * X t + ρ t * u t + E (t + 1) := by
    intro t ht
    simp only [hE, hu, hWd, dG]
    rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [Tc_step N _ X ht, Tc_step N _ ρ ht, hDT h]
    have hYh : Tc N (fun k => b h ^ k) ρ 0 = Y h := by rw [hYd]
    simp only [hq]
    rw [hYh]
    have := (hY h).ne'
    field_simp
    ring
  have hEend : E (N + 1) = 0 := by simp [hE, dG, Tc_end]
  have hρp : ∀ t, 1 ≤ t → t ≤ N → 0 < ρ t ^ p := fun t _ h2 => Real.rpow_pos_of_pos (hρ t h2) p
  -- E_t has the sign of X_t
  have hEX : ∀ t, 1 ≤ t → t ≤ N → ρ t * E t = p * ρ t ^ p * X t := fun t h1 h2 =>
    (hlin t h1 h2).symm
  have hF : ∀ t, 1 ≤ t → t ≤ N →
      ρ t * (E (t + 1) + ρ t * u t) = (p * ρ t ^ p - W t * ρ t) * X t := by
    intro t h1 h2
    have := hstep t h2
    have h3 := hEX t h1 h2
    have : E (t + 1) + ρ t * u t = E t - W t * X t := by linarith
    rw [this]
    linear_combination h3
  have hcoef : ∀ t, 1 ≤ t → t ≤ N → 0 < p * ρ t ^ p - W t * ρ t := by
    intro t h1 h2
    have := hw t h1 h2
    have := hρp t h1 h2
    nlinarith
  have hapos : ∀ t, 1 ≤ t → t ≤ N → 0 < p * ρ t ^ p := fun t h1 h2 =>
    mul_pos (by linarith) (hρp t h1 h2)
  -- sign transfer lemma: ρ * Z = a * X with ρ, a > 0
  have sgn : ∀ {r a Z x : ℝ}, 0 < r → 0 < a → r * Z = a * x → ((0 ≤ x ↔ 0 ≤ Z) ∧ (x ≤ 0 ↔ Z ≤ 0)) := by
    intro r a Z x hr ha e
    constructor
    · constructor
      · intro hx; by_contra hz; push Not at hz; nlinarith [mul_nonneg ha.le hx, mul_neg_of_pos_of_neg hr hz]
      · intro hz; by_contra hx; push Not at hx; nlinarith [mul_nonneg hr.le hz, mul_neg_of_pos_of_neg ha hx]
    · constructor
      · intro hx; by_contra hz; push Not at hz; nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hx, mul_pos hr hz]
      · intro hz; by_contra hx; push Not at hx; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hz, mul_pos ha hx]
  have hrec : RecS N X E u ρ := by
    refine ⟨⟨fun t _ h2 => hρ t h2, hEend, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t h1 h2; exact (sgn (hρ t h2) (hapos t h1 h2) (hEX t h1 h2)).1
    · intro t h1 h2; exact (sgn (hρ t h2) (hapos t h1 h2) (hEX t h1 h2)).2
    · intro t h1 h2 hf
      exact (sgn (hρ t h2) (hcoef t h1 h2) (hF t h1 h2)).1.2 hf
    · intro t h1 h2 hf
      exact (sgn (hρ t h2) (hcoef t h1 h2) (hF t h1 h2)).2.2 hf
    · intro t h1 h2 hx
      have h := hF t h1 h2
      rw [hx, mul_zero] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (hρ t h2).ne'
      · exact h'
  -- group households by patience value (as in `unique_fix_general`)
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = univ.image b := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → ℝ,
      B = fun j => if hj : j < S.card then S.orderEmbOfFin rfl ⟨j, hj⟩ else 1 := ⟨_, rfl⟩
  have hBval : ∀ j (hj : j < S.card), B j = S.orderEmbOfFin rfl ⟨j, hj⟩ := fun j hj => by
    rw [hBd]
    dsimp only
    rw [dite_eq_left hj]
  have hBpos : ∀ j < S.card, 0 < B j := fun j hj => by
    have hmem : B j ∈ S := by rw [hBval j hj]; exact S.orderEmbOfFin_mem rfl _
    rw [hS] at hmem
    obtain ⟨h, _, e⟩ := mem_image.mp hmem
    rw [← e]
    exact hbpos h
  have hBm : ∀ i j, i < j → j < S.card → B i < B j := fun i j hij hj => by
    rw [hBval i (by omega), hBval j hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  have hre : ∀ g : ℝ → ℝ, ∑ v ∈ S, g v = ∑ j ∈ range S.card, g (B j) := by
    intro g
    have e1 : ∑ v ∈ S, g v = ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) := by
      conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl]
      rw [sum_map]
      rfl
    rw [e1, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [hBval i i.2]
  have hgroup : ∀ t : ℕ, ∑ h, -(q h * D (b h)) * b h ^ t
      = ∑ v ∈ S, -((∑ h ∈ univ.filter (fun h => b h = v), q h) * D v) * v ^ t := by
    intro t
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := b)
      (fun h _ => by rw [hS]; exact mem_image_of_mem b (mem_univ h))]
    refine sum_congr rfl fun v _ => ?_
    rw [show ∑ h ∈ univ.filter (fun h => b h = v), -(q h * D (b h)) * b h ^ t
        = ∑ h ∈ univ.filter (fun h => b h = v), q h * (-(D v) * v ^ t) from
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]; ring, ← sum_mul]
    ring
  have hu' : ∀ t, u t = ∑ j ∈ range S.card,
      -((∑ h ∈ univ.filter (fun h => b h = B j), q h) *
        ∑ k ∈ range (N + 1), B j ^ k * X k) * B j ^ t := by
    intro t
    rw [show u t = ∑ h, -(q h * D (b h)) * b h ^ t from rfl, hgroup t, hre]
  have hcore := core_general (B := B) (Q := fun j => ∑ h ∈ univ.filter (fun h => b h = B j), q h)
    hrec hX0 hBpos hBm (fun j _ => sum_nonneg fun h _ => hqnn h) hu'
  intro k hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, hX0]
  · exact hcore k hk0 hk

/-- Non-vacuity witness for `lin_kernel_zero`: horizon `N = 1`, two
households with weights `π = ![1, 5 / 8]` and patience `b = ![1, 4]`,
`κ = 1 / 2` and constant fixed point `ρ = 1` (at date `1`,
`G = 1 * (1 / 2) + (5 / 8) * (4 / 5) = 1 = ρ 1`). Every hypothesis is
checked and the headline is applied to an arbitrary direction `X`. -/
theorem witness_lin_kernel_zero :
    (∀ h : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) h) ∧
    (∀ h : Fin 2, 0 ≤ (![1, 5 / 8] : Fin 2 → ℝ) h) ∧
    (0 < (1 / 2 : ℝ)) ∧ ((1 / 2 : ℝ) < 1) ∧
    IsFix 1 (![1, 5 / 8] : Fin 2 → ℝ)
      (fun (h : Fin 2) (k : ℕ) => (![1, 4] : Fin 2 → ℝ) h ^ k) (1 / 2)
      (fun _ : ℕ => (1 : ℝ)) ∧
    ∀ X : ℕ → ℝ, X 0 = 0 →
      (∀ t : ℕ, 1 ≤ t → t ≤ 1 →
        (1 / 2 : ℝ)⁻¹ * (fun _ : ℕ => (1 : ℝ)) t ^ (1 / 2 : ℝ)⁻¹ * X t =
          (fun _ : ℕ => (1 : ℝ)) t *
            dG 1 (![1, 5 / 8] : Fin 2 → ℝ) (![1, 4] : Fin 2 → ℝ)
              (fun _ : ℕ => (1 : ℝ)) X t) →
      ∀ t : ℕ, t ≤ 1 → X t = 0 := by
  have hf : IsFix 1 (![1, 5 / 8] : Fin 2 → ℝ)
      (fun (h : Fin 2) (k : ℕ) => (![1, 4] : Fin 2 → ℝ) h ^ k) (1 / 2)
      (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun k _ => by norm_num, fun t ht1 ht2 => ?_⟩
    interval_cases t
    norm_num [G, Tc, Fin.sum_univ_two,
      show Finset.Ico 1 (1 + 1) = {1} from by decide,
      show Finset.Ico 0 (1 + 1) = {0, 1} from by decide]
  refine ⟨fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, by norm_num, by norm_num, hf,
    fun X hX0 hlin => ?_⟩
  exact lin_kernel_zero 1 (![1, 5 / 8] : Fin 2 → ℝ)
    (![1, 4] : Fin 2 → ℝ) (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) (1 / 2) (by norm_num)
    (by norm_num) (fun _ : ℕ => (1 : ℝ)) hf X hX0 hlin

/-- NEGATIVE for `lin_kernel_zero`, dropping the named hypothesis
`hκ1 : κ < 1`. The same weights, patience and fixed point `ρ = 1` with
`κ = 20 / 7` satisfy every other hypothesis, but the direction
`X = ![0, 1]` (as a sequence) with `X 0 = 0` solves the linearised
equation at `t = 1`: both sides equal `7 / 20`, since
`dG = 1 * (1 / 4) + (5 / 8) * (4 / 25) = 7 / 20`. So the kernel is
nonzero without `κ < 1`. -/
theorem lin_kernel_zero_NEGATIVE :
    (∀ h : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) h) ∧
    (∀ h : Fin 2, 0 ≤ (![1, 5 / 8] : Fin 2 → ℝ) h) ∧
    (0 < (20 / 7 : ℝ)) ∧ ¬ ((20 / 7 : ℝ) < 1) ∧
    IsFix 1 (![1, 5 / 8] : Fin 2 → ℝ)
      (fun (h : Fin 2) (k : ℕ) => (![1, 4] : Fin 2 → ℝ) h ^ k) (20 / 7)
      (fun _ : ℕ => (1 : ℝ)) ∧
    (fun t : ℕ => if t = 0 then (0 : ℝ) else 1) 0 = 0 ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ 1 →
      (20 / 7 : ℝ)⁻¹ * (fun _ : ℕ => (1 : ℝ)) t ^ (20 / 7 : ℝ)⁻¹ *
          (fun t : ℕ => if t = 0 then (0 : ℝ) else 1) t =
        (fun _ : ℕ => (1 : ℝ)) t *
          dG 1 (![1, 5 / 8] : Fin 2 → ℝ) (![1, 4] : Fin 2 → ℝ)
            (fun _ : ℕ => (1 : ℝ))
            (fun t : ℕ => if t = 0 then (0 : ℝ) else 1) t) ∧
    ¬ (∀ t : ℕ, t ≤ 1 →
      (fun t : ℕ => if t = 0 then (0 : ℝ) else 1) t = 0) := by
  have hf : IsFix 1 (![1, 5 / 8] : Fin 2 → ℝ)
      (fun (h : Fin 2) (k : ℕ) => (![1, 4] : Fin 2 → ℝ) h ^ k) (20 / 7)
      (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun k _ => by norm_num, fun t ht1 ht2 => ?_⟩
    interval_cases t
    norm_num [G, Tc, Fin.sum_univ_two,
      show Finset.Ico 1 (1 + 1) = {1} from by decide,
      show Finset.Ico 0 (1 + 1) = {0, 1} from by decide]
  refine ⟨fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, by norm_num, by norm_num, hf,
    rfl, fun t ht1 ht2 => ?_, fun h => by
      have h1 := h 1 (by norm_num)
      norm_num at h1⟩
  interval_cases t
  norm_num [dG, Tc, Fin.sum_univ_two,
    show Finset.Ico 1 (1 + 1) = {1} from by decide,
    show Finset.Ico 0 (1 + 1) = {0, 1} from by decide]

#print axioms LinearNondegenerate.lin_kernel_zero
#print axioms LinearNondegenerate.witness_lin_kernel_zero
#print axioms LinearNondegenerate.lin_kernel_zero_NEGATIVE

end LinearNondegenerate
