import ShareForgetting
import IntermittentContrib

/-! Stage 612 (draft): a stationary share distribution when every household contributes (Letac's backward
iteration).

The share step is `F a x = next x (g a) (e a)`, for states `a ∈ A`, with `0 ≤ g a ≤ G`, `e a ≥ ε > 0` and
`∑ g a + ∑ e a ≤ D`. For a sequence of states `ω : ℕ → A`, compose the maps backward:
`Z 0 ω x = x`, `Z (n+1) ω x = F (ω 0) (Z n (shift ω) x)`, so `Z n ω = F (ω 0) ∘ … ∘ F (ω (n−1))`.

(i)   `floor`: every step lands in shares `≥ φ = ε / D`; `Rb_floor`: such shares are within ratio `1/φ²`.
(ii)  `Z_contract`: `Z n ω x` and `Z n ω y` are within ratio `1 + θ̄ⁿ (R − 1)` (stage 611, applied backward).
(iii) `Z_cauchy`, `Z_tendsto`: `Z n ω x₀` converges for EVERY `ω`, geometrically, to a limit `Zlim ω`.
(iv)  `Zlim_indep`: the limit does not depend on the starting shares.
(v)   `Zlim_fixed`: `Zlim ω = F (ω 0) (Zlim (shift ω))`.
(vi)  `Zlim_measurable`, `law_shift`: if `ω` has a shift-invariant law (e.g. i.i.d. states), then
      `law (Zlim) = law (Zlim ∘ shift)`.

With (v) and (vi), and `ω 0` independent of `shift ω` (i.i.d. states), the law of `Zlim` is invariant under one share
step: it is a stationary law. The last sentence (the product-measure step) is PROVED ON PAPER only; (i)–(vi) are
Lean drafts. Uniqueness and convergence in law from every start follow from (ii) on paper.
Status: PROVED ON PAPER, Lean draft (i)–(vi) not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace StationaryShares
open ShareDynamics ShareForgetting

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*}

/-- Shift of a state sequence. -/
def shift (ω : ℕ → A) : ℕ → A := fun n => ω (n + 1)

variable (g e : A → H → ℝ)

/-- Backward composition of the share maps. -/
def Z : ℕ → (ℕ → A) → (H → ℝ) → (H → ℝ)
  | 0, _, x => x
  | n + 1, ω, x => next (Z n (shift ω) x) (g (ω 0)) (e (ω 0))

variable {g e}

omit [Nonempty H] in
theorem Z_succ' (n : ℕ) (ω : ℕ → A) (x : H → ℝ) :
    Z g e (n + 1) ω x = Z g e n ω (next x (g (ω n)) (e (ω n))) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    change next (Z g e (n + 1) (shift ω) x) (g (ω 0)) (e (ω 0)) = Z g e (n + 1) ω _
    rw [ih (shift ω)]
    rfl

/-- (i) One step lands above the floor `ε / D`. -/
theorem floor {x g' e' : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (hg : ∀ h, 0 ≤ g' h)
    {ε D : ℝ} (hε : 0 < ε) (he : ∀ h, ε ≤ e' h) (hD : ∑ k, g' k + ∑ k, e' k ≤ D) (h : H) :
    ε / D ≤ next x g' e' h := by
  have hraw : ∀ k, ε ≤ raw x g' e' k := fun k => by unfold raw; nlinarith [mul_nonneg (hx k) (hg k), he k]
  have hpos : 0 < ∑ k, raw x g' e' k :=
    sum_pos (fun k _ => hε.trans_le (hraw k)) univ_nonempty
  have hsum := (IntermittentContrib.raw_sum_le (e := e') hx hx1 hg).trans hD
  unfold next
  calc ε / D ≤ ε / ∑ k, raw x g' e' k := div_le_div_of_nonneg_left hε.le hpos hsum
    _ ≤ raw x g' e' h / ∑ k, raw x g' e' k := div_le_div_of_nonneg_right (hraw h) hpos.le

omit [Nonempty H] in
theorem le_one_of_sum {x : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (h : H) : x h ≤ 1 := by
  rw [← hx1]; exact single_le_sum (fun k _ => hx k) (mem_univ h)

omit [Nonempty H] in
/-- (i) Shares above `φ` are within ratio `1/φ²`. -/
theorem Rb_floor {x y : H → ℝ} {φ : ℝ} (hφ : 0 < φ) (hxφ : ∀ h, φ ≤ x h) (hyφ : ∀ h, φ ≤ y h)
    (hx1 : ∑ k, x k = 1) (hy1 : ∑ k, y k = 1) : Rb x y (1 / φ ^ 2) := by
  intro i j
  have hx0 : ∀ h, 0 ≤ x h := fun h => hφ.le.trans (hxφ h)
  have hy0 : ∀ h, 0 ≤ y h := fun h => hφ.le.trans (hyφ h)
  have hxi := le_one_of_sum hx0 hx1 i
  have hyj := le_one_of_sum hy0 hy1 j
  have hyi := hφ.trans_le (hyφ i)
  have hxj := hφ.trans_le (hxφ j)
  rw [div_div_div_eq, div_le_div_iff₀ (mul_pos hyi hxj) (pow_pos hφ 2)]
  nlinarith [mul_le_mul (hyφ i) (hxφ j) hφ.le hyi.le, mul_le_mul hxi hyj (hy0 j) zero_le_one,
    mul_nonneg (hx0 i) (hy0 j)]

/-- Standing bounds on the states. -/
structure Bounds (g e : A → H → ℝ) (G ε D : ℝ) : Prop where
  hg : ∀ a h, 0 ≤ g a h
  hgG : ∀ a h, g a h ≤ G
  hε : 0 < ε
  he : ∀ a h, ε ≤ e a h
  hD : ∀ a, ∑ k, g a k + ∑ k, e a k ≤ D

/-- Positivity and unit sum are preserved by the backward composition. -/
theorem Z_simplex {G ε D : ℝ} (hb : Bounds g e G ε D) {x : H → ℝ} (hx : ∀ h, 0 < x h)
    (hx1 : ∑ k, x k = 1) : ∀ n ω, (∀ h, 0 < Z g e n ω x h) ∧ ∑ k, Z g e n ω x k = 1 := by
  intro n
  induction n with
  | zero => intro ω; exact ⟨hx, hx1⟩
  | succ n ih =>
    intro ω
    obtain ⟨hp, hs⟩ := ih (shift ω)
    exact ⟨next_pos hp (hb.hg _) hb.hε (hb.he _), next_sum hp (hb.hg _) hb.hε (hb.he _)⟩

/-- (ii) Backward compositions contract (stage 611, generalised over the state sequence). -/
theorem Z_contract {G ε D : ℝ} (hb : Bounds g e G ε D) {x y : H → ℝ} (hx : ∀ h, 0 < x h)
    (hy : ∀ h, 0 < y h) (hx1 : ∑ k, x k = 1) (hy1 : ∑ k, y k = 1) {R : ℝ} (hR : Rb x y R) :
    ∀ n ω, Rb (Z g e n ω x) (Z g e n ω y) (1 + (G / (G + ε)) ^ n * (R - 1)) := by
  intro n
  induction n with
  | zero =>
    intro ω
    rw [show (1 : ℝ) + (G / (G + ε)) ^ 0 * (R - 1) = R by ring]
    exact hR
  | succ n ih =>
    intro ω
    obtain ⟨hxp, hxs⟩ := Z_simplex hb hx hx1 n (shift ω)
    obtain ⟨hyp, hys⟩ := Z_simplex hb hy hy1 n (shift ω)
    have := step hxp hyp hxs hys (hb.hg (ω 0)) (hb.hgG (ω 0)) hb.hε (hb.he (ω 0)) (ih (shift ω))
    intro i j
    refine (this i j).trans (le_of_eq ?_)
    ring

theorem theta_bounds {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] :
    0 ≤ G / (G + ε) ∧ G / (G + ε) < 1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨h⟩ := ‹Nonempty H›
  have hG : 0 ≤ G := (hb.hg a h).trans (hb.hgG a h)
  have hε := hb.hε
  exact ⟨div_nonneg hG (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩

theorem D_pos {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] : 0 < D := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨h⟩ := ‹Nonempty H›
  have h1 : 0 ≤ ∑ k, g a k := sum_nonneg fun k _ => hb.hg a k
  have h2 : e a h ≤ ∑ k, e a k :=
    single_le_sum (fun k _ => hb.hε.le.trans (hb.he a k)) (mem_univ h)
  linarith [hb.hD a, hb.he a h, hb.hε]

/-- (ii') Two starts above the floor: coordinates of `Z n ω x`, `Z n ω y` differ by at most
`θ̄ⁿ (1/φ² − 1)`. -/
theorem Z_close {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x y : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x h) (hyφ : ∀ h, ε / D ≤ y h) (hx1 : ∑ k, x k = 1) (hy1 : ∑ k, y k = 1)
    (n : ℕ) (ω : ℕ → A) (h : H) :
    |Z g e n ω x h - Z g e n ω y h| ≤ (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1) := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hx : ∀ h, 0 < x h := fun h => hφ.trans_le (hxφ h)
  have hy : ∀ h, 0 < y h := fun h => hφ.trans_le (hyφ h)
  obtain ⟨hxp, hxs⟩ := Z_simplex hb hx hx1 n ω
  obtain ⟨hyp, hys⟩ := Z_simplex hb hy hy1 n ω
  have := close hxp hyp hxs hys (Z_contract hb hx hy hx1 hy1 (Rb_floor hφ hxφ hyφ hx1 hy1) n ω) h
  linarith

/-- One share step from any share vector lands above the floor. -/
theorem next_floor {G ε D : ℝ} (hb : Bounds g e G ε D) {x : H → ℝ} (hx : ∀ h, 0 < x h)
    (hx1 : ∑ k, x k = 1) (a : A) (h : H) : ε / D ≤ next x (g a) (e a) h :=
  floor (fun k => (hx k).le) hx1 (hb.hg a) hb.hε (hb.he a) (hb.hD a) h

/-- (iii) Geometric Cauchy bound for the backward iterates. -/
theorem Z_cauchy {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) (ω : ℕ → A) :
    CauchySeq fun n => Z g e n ω x₀ := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hx : ∀ h, 0 < x₀ h := fun h => hφ.trans_le (hxφ h)
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hC : 0 ≤ 1 / (ε / D) ^ 2 - 1 := by
    have hxh := le_one_of_sum (fun k => (hx k).le) hx1 (Classical.arbitrary H)
    have : ε / D ≤ 1 := (hxφ _).trans hxh
    rw [sub_nonneg, le_div_iff₀ (pow_pos hφ 2), one_mul]
    nlinarith
  refine cauchySeq_of_le_geometric (G / (G + ε)) (1 / (ε / D) ^ 2 - 1) hθ1 fun n => ?_
  rw [dist_pi_le_iff (by positivity)]
  intro h
  rw [Real.dist_eq, Z_succ']
  exact (Z_close hb hxφ (fun k => next_floor hb hx hx1 (ω n) k) hx1
    (next_sum hx (hb.hg _) hb.hε (hb.he _)) n ω h).trans (le_of_eq (mul_comm _ _))

/-- The backward limit (starting from a fixed share vector `x₀`). -/
def Zlim (g e : A → H → ℝ) (x₀ : H → ℝ) (ω : ℕ → A) : H → ℝ := limUnder atTop fun n => Z g e n ω x₀

/-- (iii) The backward iterates converge on every path. -/
theorem Z_tendsto {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) (ω : ℕ → A) :
    Tendsto (fun n => Z g e n ω x₀) atTop (𝓝 (Zlim g e x₀ ω)) :=
  (Z_cauchy hb hxφ hx1 ω).tendsto_limUnder

/-- (iv) The limit does not depend on the start. -/
theorem Zlim_indep {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x₀ y₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hyφ : ∀ h, ε / D ≤ y₀ h) (hx1 : ∑ k, x₀ k = 1)
    (hy1 : ∑ k, y₀ k = 1) (ω : ℕ → A) : Zlim g e x₀ ω = Zlim g e y₀ ω := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hdiff : Tendsto (fun n => Z g e n ω x₀ - Z g e n ω y₀) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro h
    have hg0 : Tendsto (fun n => (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (1 / (ε / D) ^ 2 - 1)
      rwa [zero_mul] at this
    refine squeeze_zero_norm (fun n => ?_) hg0
    simpa [Real.norm_eq_abs] using Z_close hb hxφ hyφ hx1 hy1 n ω h
  have := (Z_tendsto hb hxφ hx1 ω).sub (Z_tendsto hb hyφ hy1 ω)
  exact sub_eq_zero.1 (tendsto_nhds_unique this hdiff)

/-- The limit lies above the floor and sums to one. -/
theorem Zlim_simplex {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) (ω : ℕ → A) :
    (∀ h, ε / D ≤ Zlim g e x₀ ω h) ∧ ∑ k, Zlim g e x₀ ω k = 1 := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hx : ∀ h, 0 < x₀ h := fun h => hφ.trans_le (hxφ h)
  have ht := Z_tendsto hb hxφ hx1 ω
  constructor
  · intro h
    refine ge_of_tendsto (tendsto_pi_nhds.1 ht h) (Eventually.of_forall fun n => ?_)
    cases n with
    | zero => exact hxφ h
    | succ n =>
      obtain ⟨hp, hs⟩ := Z_simplex hb hx hx1 n (shift ω)
      exact next_floor hb hp hs (ω 0) h
  · have hs : Tendsto (fun n => ∑ k, Z g e n ω x₀ k) atTop (𝓝 (∑ k, Zlim g e x₀ ω k)) :=
      tendsto_finsetSum _ fun k _ => tendsto_pi_nhds.1 ht k
    have h1 : (fun n => ∑ k, Z g e n ω x₀ k) = fun _ => (1 : ℝ) :=
      funext fun n => (Z_simplex hb hx hx1 n ω).2
    rw [h1] at hs
    exact (tendsto_nhds_unique tendsto_const_nhds hs).symm

omit [Nonempty H] in
/-- The share step is continuous at a positive share vector. -/
theorem next_tendsto {u : ℕ → H → ℝ} {L g' e' : H → ℝ} (hu : Tendsto u atTop (𝓝 L))
    (hpos : 0 < ∑ k, raw L g' e' k) :
    Tendsto (fun n => next (u n) g' e') atTop (𝓝 (next L g' e')) := by
  have hraw : ∀ k, Tendsto (fun n => raw (u n) g' e' k) atTop (𝓝 (raw L g' e' k)) := fun k => by
    unfold raw
    exact ((tendsto_pi_nhds.1 hu k).mul_const _).add_const _
  have hsum : Tendsto (fun n => ∑ k, raw (u n) g' e' k) atTop (𝓝 (∑ k, raw L g' e' k)) :=
    tendsto_finsetSum _ fun k _ => hraw k
  rw [tendsto_pi_nhds]
  intro h
  unfold next
  exact (hraw h).div hsum hpos.ne'

/-- (v) The limit is a fixed point of the backward step. -/
theorem Zlim_fixed {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) (ω : ℕ → A) :
    Zlim g e x₀ ω = next (Zlim g e x₀ (shift ω)) (g (ω 0)) (e (ω 0)) := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  obtain ⟨hLφ, -⟩ := Zlim_simplex hb hxφ hx1 (shift ω)
  have hpos : 0 < ∑ k, raw (Zlim g e x₀ (shift ω)) (g (ω 0)) (e (ω 0)) k := by
    refine sum_pos (fun k _ => ?_) univ_nonempty
    unfold raw
    nlinarith [mul_nonneg (hφ.le.trans (hLφ k)) (hb.hg (ω 0) k), hb.he (ω 0) k, hb.hε]
  have h1 := next_tendsto (Z_tendsto hb hxφ hx1 (shift ω)) hpos
  have h2 : Tendsto (fun n => Z g e (n + 1) ω x₀) atTop (𝓝 (Zlim g e x₀ ω)) :=
    (tendsto_add_atTop_iff_nat 1).2 (Z_tendsto hb hxφ hx1 ω)
  exact tendsto_nhds_unique h2 h1

/-- (vi) Measurability of the limit, given measurable iterates. -/
theorem Zlim_measurable [MeasurableSpace A] {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A]
    [MeasurableSpace (ℕ → A)] {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    (hZm : ∀ n, Measurable fun ω => Z g e n ω x₀) : Measurable (Zlim g e x₀) :=
  measurable_of_tendsto_metrizable' atTop hZm (tendsto_pi_nhds.2 fun ω => Z_tendsto hb hxφ hx1 ω)

omit [Nonempty H] in
/-- (vi) Under a shift-invariant law of the states, `Zlim` and `Zlim ∘ shift` have the same law. -/
theorem law_shift [MeasurableSpace A] [MeasurableSpace (ℕ → A)] {μ : Measure (ℕ → A)}
    {x₀ : H → ℝ} (hsm : Measurable (shift : (ℕ → A) → (ℕ → A))) (hZ : Measurable (Zlim g e x₀))
    (hinv : μ.map shift = μ) :
    μ.map (Zlim g e x₀ ∘ shift) = μ.map (Zlim g e x₀) := by
  rw [← Measure.map_map hZ hsm, hinv]

end StationaryShares

end

#print axioms StationaryShares.Z_cauchy
#print axioms StationaryShares.Zlim_indep
#print axioms StationaryShares.Zlim_fixed
#print axioms StationaryShares.law_shift
