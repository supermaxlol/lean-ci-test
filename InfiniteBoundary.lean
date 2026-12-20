/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import BalancedGrowthPath

/-!
# Infinite-horizon failure boundaries (Stage 1023)

Setting of Stages 1021-1022: the infinite-horizon equilibrium `InfEq` of the integrated economy
(constant saving share `s > 0`, given fractions `κ_i > 0`, incomes `m_i` fixed in the hours
decision, Stage 1006's `Hyp`) and its growth version `GrowthEq` with technology `(1 + g)^t`.
Stages 1021-1022 need `0 < δ < 1`, `λ < 1`, the patient share `s*` (for the Ramsey limit) and
`δ + g > 0` (for balanced growth). This stage shows what happens at each boundary. Earlier
failure theorems are imported, not reproved.

**A path lemma.** `path_infEq_of`: Stage 1014's constructed path is an infinite-horizon
equilibrium whenever capital stays positive, the issuance rate is non-negative and `δ < 1`
(the `issue` field is now the financing equation `Finances`, so the constructed rate
`issueRate …` only satisfies it for `δ < 1`), for any `s`. So the statements below are about
equilibria that **exist**; none is vacuous — except at `δ = 1`, where none exists.

**`δ = 0`: unbounded capital.** `delta_zero`: an infinite-horizon equilibrium exists from every
start, its capital tends to `+∞`, and there is no stationary state (Stage 1016's
`delta_zero_fails`, Stage 1009's `no_depreciation_diverges`).

**`δ = 1`: issuance cannot finance investment, and no equilibrium exists (NEGATIVE).**
`delta_one`: there is no infinite-horizon equilibrium at `δ = 1` (for `s > 0`). The `issue`
field is the financing equation `Finances 1 K_t I_t γ_t`, i.e. `0 = I_t`, while accumulation
gives `I_t = s Y_t > 0`. This replaces the earlier statement, in which a formal equilibrium
existed only because Lean's `x / 0 = 0` set `γ_t = issueRate 1 K I = 0`; with the equation in
place of the quotient that artefact is gone, and `delta_one_exists` is withdrawn as false.

**`λ = 1`: no floor and no unique split.**

* `lambda_one_vanishes'`: with all new units sold and `κ_k < κ_h`, `x_0 h > 0`, household
  `k`'s share tends to `0` in every infinite-horizon equilibrium (Stage 1016's
  `lambda_one_vanishes`).
* `lambda_one_any_split`: with equal fractions, for every split `y` on the simplex the stationary
  state with split `y` is an infinite-horizon equilibrium: the split never moves and the long-run
  distribution is whatever it was at the start (Stage 1016's `lambda_one_not_unique`).

**`s ≠ s*`: the wrong limit.** `wrong_saving`: the equilibrium still converges, to intensity
`k_s = (s A / δ)^(1/(1-α))`, which is not the patient Ramsey intensity `K*_δ` (Stage 1016's
`wrong_saving_limit`, Stage 1009's `wrong_saving`). `no_saving`: with `s = 0` capital wears away
to `0` (Stage 1009's `no_saving_collapses`).

**`δ + g ≤ 0`: no balanced growth path.** With `1 + g > 0` the detrended depreciation
`δ' = (δ + g)/(1 + g)` is `≤ 0`.

* `nonpos_lower`, `nonpos_diverges`: with `δ ≤ 0` capital grows at least linearly and tends to
  `+∞` (this extends Stage 1009's `δ = 0` result to `δ < 0`).
* `no_stationary_nonpos`: no stationary state exists when `δ ≤ 0`.
* `growth_no_bgp`: for `δ + g ≤ 0` a growth equilibrium exists from every start, its detrended
  capital `K_t/(1+g)^t` tends to `+∞`, and no growth equilibrium is a balanced path
  `K_t = k (1 + g)^t`. (For `δ + g > 0` one exists: Stage 1022's `bgp_exists`.)

Status: **PROVED** (NEGATIVE results at each boundary), for the economy of Stages 1014-1022.

**Not claimed here.** Boundaries of the economy with optimal saving; `1 + g ≤ 0` (technology not
positive); the hours decision with dividend income.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace InfiniteBoundary
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  IntegratedStationary IntegratedStability InfiniteEquilibrium BalancedGrowthPath
  ModifiedGoldenRule DepreciationGolden

variable {I : Type*} [Fintype I]
variable {μ m φ κ : I → ℝ} {A α s δ lam K0 : ℝ} {i0 : I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-! ## The constructed path, with only `δ < 1` (no lower bound on `δ`) -/

/-- **The constructed path is an equilibrium whenever capital stays positive, the issuance
rate is non-negative and `δ < 1`** (needed so the constructed rate satisfies the financing
equation `Finances`). -/
theorem path_infEq_of [Nonempty I] (H : Hyp μ m φ A α i0) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) {x0 : I → ℝ} (hx0 : Simplex x0)
    (hpos : ∀ t, 0 < Kp μ m φ A α s δ K0 t) (hγ : ∀ t, 0 ≤ γp μ m φ A α s δ K0 t) :
    InfEq μ m φ κ A α s δ lam (Kp μ m φ A α s δ K0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0) := by
  have hL : ∀ t, 0 < Lp μ m φ A α s δ K0 t ∧
      Lp μ m φ A α s δ K0 t = Lsup μ m φ (wp μ m φ A α s δ K0 t) := fun t =>
    Leq_spec H (hpos t)
  have hw : ∀ t, 0 < wp μ m φ A α s δ K0 t := fun t =>
    (prices_pos A α _ _ H.hα H.hα1 H.hA (hpos t) (hL t).1).1
  exact
    { K_pos := hpos
      L_pos := fun t => (hL t).1
      hours_nonneg := fun t i => (lopt_mem (hw t) (H.hm i) (H.hφ i)).1
      hours := fun t i => HouseholdPlan.lopt_intra (hw t) (H.hm i) (H.hφ i)
      clear := fun t => (hL t).2
      wage_eq := fun _ => rfl
      rent_eq := fun _ => rfl
      accum := fun t => Kp_succ t
      issue := fun t => (eq_issueRate_iff _ _ _ _ hδ1 (hpos t)).1 rfl
      shares := fun _ => rfl
      simplex := fun t => sharePath_simplex _ lam κ x0 hγ hl0 hl1 hκ hx0 t }

/-- The issuance rate of the constructed path is positive when `δ < 1` and capital is
positive. -/
theorem γp_pos_of (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (hpos : ∀ t, 0 < Kp μ m φ A α s δ K0 t) (t : ℕ) : 0 < γp μ m φ A α s δ K0 t := by
  refine (IntegratedIssuance.rate_pos δ _ _ hδ1 (hpos t)).2 ?_
  rw [invest_eq]
  exact mul_pos hs (output_pos H.hA (hpos t) (Leq_spec H (hpos t)).1)

/-! ## Non-positive depreciation -/

/-- **With `δ ≤ 0` capital grows at least linearly.** -/
theorem nonpos_lower (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : δ ≤ 0) (h0 : 0 < K0) (t : ℕ) :
    K0 + (t : ℝ) * (s * output A α K0 (lo μ φ i0)) ≤ capPath μ m φ A α s δ K0 t := by
  set c := s * output A α K0 (lo μ φ i0) with hc
  have hc0 : 0 < c := mul_pos hs (output_pos H.hA h0 (lo_pos H))
  induction t with
  | zero => simp [capPath]
  | succ t ih =>
    set K := capPath μ m φ A α s δ K0 t with hKdef
    have hKK : K0 ≤ K :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg t) hc0.le)) ih
    have hK : 0 < K := lt_of_lt_of_le h0 hKK
    have hY : output A α K0 (lo μ φ i0) ≤ output A α K (Leq μ m φ A α K) :=
      output_mono H h0 hKK (lo_pos H) (Leq_bounds H hK).1
    show K0 + ((t + 1 : ℕ) : ℝ) * c ≤ s * output A α K (Leq μ m φ A α K) + (1 - δ) * K
    have h1 := mul_le_mul_of_nonneg_left hY hs.le
    have h2 : K ≤ (1 - δ) * K := by nlinarith
    push_cast
    linarith

theorem nonpos_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : δ ≤ 0) (h0 : 0 < K0) (t : ℕ) :
    0 < capPath μ m φ A α s δ K0 t := by
  have h := nonpos_lower H hs hδ h0 t
  have : 0 ≤ (t : ℝ) * (s * output A α K0 (lo μ φ i0)) :=
    mul_nonneg (Nat.cast_nonneg t) (mul_pos hs (output_pos H.hA h0 (lo_pos H))).le
  linarith

/-- **With `δ ≤ 0` capital tends to infinity.** -/
theorem nonpos_diverges (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : δ ≤ 0) (h0 : 0 < K0) :
    Tendsto (capPath μ m φ A α s δ K0) atTop atTop := by
  have hc0 : 0 < s * output A α K0 (lo μ φ i0) := mul_pos hs (output_pos H.hA h0 (lo_pos H))
  have hlim : Tendsto (fun t : ℕ => K0 + (t : ℝ) * (s * output A α K0 (lo μ φ i0))) atTop
      atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hc0)
  exact tendsto_atTop_mono (nonpos_lower H hs hδ h0) hlim

/-- **No stationary state with `δ ≤ 0`.** -/
theorem no_stationary_nonpos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : δ ≤ 0) {Ks Ls ws rs γs : ℝ}
    {ℓs xs : I → ℝ} : ¬ IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs := by
  intro S
  have hY := mul_pos hs (output_pos (α := α) H.hA S.K_pos S.L_pos)
  have h := S.accum
  have : δ * Ks ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ S.K_pos.le
  linarith

/-! ## `δ = 0` -/

/-- **No depreciation: equilibria exist, capital is unbounded, and there is no stationary
state.** -/
theorem delta_zero [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ} (hx0 : Simplex x0) :
    InfEq μ m φ κ A α s 0 lam (Kp μ m φ A α s 0 K0) (Lp μ m φ A α s 0 K0)
      (wp μ m φ A α s 0 K0) (rp μ m φ A α s 0 K0) (γp μ m φ A α s 0 K0)
      (ℓp μ m φ A α s 0 K0) (xp μ m φ κ A α s 0 lam K0 x0) ∧
    (∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}, InfEq μ m φ κ A α s 0 lam K L w r γ ℓ x →
      Tendsto K atTop atTop) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ IsStationary μ m φ κ A α s 0 lam Ks Ls ws rs γs ℓs xs := by
  have hpos := nonpos_pos H hs le_rfl h0
  refine ⟨path_infEq_of H zero_lt_one hl0 hl1 hκ hx0 hpos
    (fun t => (γp_pos_of H hs zero_lt_one hpos t).le), fun {K L w r γ ℓ x} E => ?_,
    fun Ks Ls ws rs γs ℓs xs => (delta_zero_fails (κ := κ) (lam := lam) (K := Ks) (L := Ls)
      (w := ws) (r := rs) (γ := γs) (ℓ := ℓs) (x := xs) H hs h0).1⟩
  obtain ⟨hK, -⟩ := InfiniteEquilibrium.unique (K0 := K 0) (x0 := x 0) H zero_lt_one E rfl rfl
  rw [hK]
  exact no_depreciation_diverges H hs (E.K_pos 0)

/-! ## `δ = 1` -/

/-- **NEGATIVE. Full depreciation: no infinite-horizon equilibrium exists at `δ = 1`.**
The `issue` field is the financing equation `Finances 1 (K t) (invest 1 (K t) (K (t+1))) (γ t)`,
i.e. `(1 - 1) * K t * γ t = invest …`, so it forces investment to be `0`; accumulation with
`s > 0` forces investment to be `s * output … > 0`. The earlier claim that a formal equilibrium
still exists at `δ = 1` (with `γ = 0`, via Lean's `x / 0 = 0` in `issueRate`) is **false** for
the equation form and is withdrawn, not reproved. -/
theorem delta_one (H : Hyp μ m φ A α i0) (hs : 0 < s) :
    ¬ ∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      InfEq μ m φ κ A α s 1 lam K L w r γ ℓ x := by
  rintro ⟨K, L, w, r, γ, ℓ, x, E⟩
  have hI : 0 < invest 1 (K 0) (K (0 + 1)) := by
    have e : invest 1 (K 0) (K (0 + 1)) = s * output A α (K 0) (L 0) := by
      unfold invest
      rw [E.accum 0]
      ring
    rw [e]
    exact mul_pos hs (output_pos H.hA (E.K_pos 0) (E.L_pos 0))
  exact (finances_delta_one_NEGATIVE (K 0) (invest 1 (K 0) (K (0 + 1))) (γ 0) hI.ne').1
    (E.issue 0)

/-! ## `λ = 1` -/

theorem x_sharePath (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (t : ℕ) :
    x t = sharePath γ lam κ (x 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [E.shares t, ih]; rfl

theorem gamma_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (t : ℕ) : 0 < γ t :=
  IntegratedFinite.rate_pos H hs hδ1 (iff_finite.1 E (t + 1)) (Nat.lt_succ_self t)

/-- **All units sold: the less patient household's share vanishes.** -/
theorem lambda_one_vanishes' [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (hκ : ∀ i, 0 < κ i) (E : InfEq μ m φ κ A α s δ 1 K L w r γ ℓ x) {h k : I}
    (hlt : κ k < κ h) (hx0h : 0 < x 0 h) : Tendsto (fun t => x t k) atTop (𝓝 0) :=
  (lambda_one_vanishes γ κ (x 0) (fun t => (gamma_pos H hs hδ1 E t).le) hκ (E.simplex 0) hlt
    hx0h).congr fun t => by rw [x_sharePath E t]

/-- **All units sold, equal fractions: every split is a stationary infinite-horizon
equilibrium.** -/
theorem lambda_one_any_split [Nonempty I] {c : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ < 1)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ (fun _ => c) A α s δ 1 Ks Ls ws rs γs ℓs xs) {y : I → ℝ}
    (hy : Simplex y) :
    InfEq μ m φ (fun _ => c) A α s δ 1 (fun _ => Ks) (fun _ => Ls) (fun _ => ws) (fun _ => rs)
      (fun _ => γs) (fun _ => ℓs) (fun _ => y) :=
  stationary_infEq (lambda_one_not_unique hc hδ hδ1 S hy)

/-! ## The wrong saving share -/

/-- **`s ≠ s*`: convergence to the wrong intensity.** -/
theorem wrong_saving [Nonempty I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (hne : s ≠ sstar α β δ) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) :
    Tendsto (fun t => K t / L t) atTop (𝓝 (ks A α s δ)) ∧ ks A α s δ ≠ kstar_d α A β δ := by
  obtain ⟨hK, hL, -⟩ := converges H hs hδ hδ1 hl0 hl1 hκ S E
  have hr := ratio_ks H hs hδ S
  refine ⟨?_, ?_⟩
  · rw [← hr]
    exact hK.div hL S.L_pos.ne'
  · rw [← hr]
    exact wrong_saving_limit H hβ hβ1 hs hδ hne S

/-- **No saving: capital wears away.** -/
theorem no_saving (hδ : 0 < δ) (hδ1 : δ ≤ 1) (K0 : ℝ) :
    Tendsto (Kp μ m φ A α 0 δ K0) atTop (𝓝 0) :=
  no_saving_collapses hδ hδ1 K0

/-! ## Growth with `δ + g ≤ 0` -/

/-- **With `δ + g ≤ 0` growth equilibria exist, detrended capital is unbounded, and there is no
balanced growth path.** -/
theorem growth_no_bgp [Nonempty I] (H : Hyp μ m φ A α i0) {g : ℝ} (hs : 0 < s)
    (hg : 0 < 1 + g) (hdg : δ + g ≤ 0) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ} (hx0 : Simplex x0) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x ∧ K 0 = K0 ∧ x 0 = x0) ∧
    (∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}, GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x →
      Tendsto (fun t => K t / tech g t) atTop atTop) ∧
    (∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}, GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x →
      ∀ k : ℝ, ¬ ∀ t, K t = k * tech g t) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ IsStationary μ m φ κ A α (sg s g) (dg δ g) lam Ks Ls ws rs γs ℓs xs := by
  have hd := dg_nonpos hdg hg
  have hs' := sg_pos hs hg
  have hpos := nonpos_pos (μ := μ) (m := m) (φ := φ) (A := A) (α := α) H hs' hd h0
  have P := path_infEq_of H (lt_of_le_of_lt hd zero_lt_one) hl0 hl1 hκ hx0 hpos
    (fun t => (γp_pos_of H hs' (lt_of_le_of_lt hd zero_lt_one) hpos t).le)
  have hE := tech_pos hg
  have hdiv : ∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ},
      GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x →
      Tendsto (fun t => K t / tech g t) atTop atTop := by
    intro K L w r γ ℓ x G
    have D := (detrend_iff hg hδ1).1 G
    obtain ⟨hK, -⟩ := InfiniteEquilibrium.unique (K0 := K 0 / tech g 0) (x0 := x 0) H
      (lt_of_le_of_lt hd zero_lt_one) D rfl rfl
    rw [hK]
    exact nonpos_diverges H hs' hd (by have := D.K_pos 0; exact this)
  rw [← undetrend hg (Kp μ m φ A α (sg s g) (dg δ g) K0),
    ← undetrend hg (wp μ m φ A α (sg s g) (dg δ g) K0)] at P
  refine ⟨⟨_, _, _, _, _, _, _, (detrend_iff hg hδ1).2 P, ?_, rfl⟩, hdiv, ?_,
    fun Ks Ls ws rs γs ℓs xs => no_stationary_nonpos H hs' hd⟩
  · show tech g 0 * Kp μ m φ A α (sg s g) (dg δ g) K0 0 = K0
    rw [tech_zero, one_mul]
    rfl
  · intro K L w r γ ℓ x G k hb
    have hk : ∀ t, K t / tech g t = k := fun t => by
      rw [hb t]
      field_simp [(hE t).ne']
    have h := hdiv G
    simp only [hk] at h
    exact not_tendsto_const_atTop k atTop h

end InfiniteBoundary

#print axioms InfiniteBoundary.path_infEq_of
#print axioms InfiniteBoundary.γp_pos_of
#print axioms InfiniteBoundary.nonpos_lower
#print axioms InfiniteBoundary.nonpos_pos
#print axioms InfiniteBoundary.nonpos_diverges
#print axioms InfiniteBoundary.no_stationary_nonpos
#print axioms InfiniteBoundary.delta_zero
#print axioms InfiniteBoundary.delta_one
#print axioms InfiniteBoundary.x_sharePath
#print axioms InfiniteBoundary.gamma_pos
#print axioms InfiniteBoundary.lambda_one_vanishes'
#print axioms InfiniteBoundary.lambda_one_any_split
#print axioms InfiniteBoundary.wrong_saving
#print axioms InfiniteBoundary.no_saving
#print axioms InfiniteBoundary.growth_no_bgp
