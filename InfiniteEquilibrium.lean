/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HorizonLimit

/-!
# Infinite-horizon dynamic equilibrium with endogenous labour (Stage 1021)

Setting of Stages 1014-1016: household types with masses `μ`, leisure weights `φ`, given
non-labour incomes `m` in the hours decision (one wage-only type `i0`, Stage 1006's `Hyp`),
saving fractions `κ > 0`, constant aggregate saving share `s > 0`, depreciation `0 < δ < 1`, and
a fraction `λ ∈ [0, 1]` of new units sold pro rata.

**Definition** (`InfEq`). Sequences `K, L, w, r, γ : ℕ → ℝ`, hours `ℓ` and shares `x` such that,
at **every** date `t : ℕ`, households choose hours at the wage `w_t` (Stage 1011's `Intra`),
labour clears, prices are marginal products, capital accumulates with the constant share `s`,
`γ_t` finances investment at the unit price — the `issue` field is the financing equation
`Finances δ K_t I_t γ_t`, i.e. `(1 - δ) K_t γ_t = I_t`, not the quotient `issueRate`
(`InfEq.issue_eq_issueRate` recovers `γ_t = issueRate …` when `δ < 1`) — shares follow the
many-saver map, and shares lie
on the simplex. Labour is endogenous at every date: `L_t` is the within-period labour
equilibrium of Stages 1006-1007 at capital `K_t`.

**Results.**

* `iff_finite`: `InfEq` holds exactly when Stage 1014's `FiniteEq … T` holds for every horizon
  `T`. So the infinite-horizon equilibrium reuses every component of Stage 1014.
* `path_infEq`: Stage 1014's constructed path is an infinite-horizon equilibrium (existence,
  by forward recursion; no fixed-point theorem).
* `unique`: every infinite-horizon equilibrium with the same `K_0`, `x_0` is that path, at every
  date. `exists_unique`: both together.
* `labour_eq`, `hours_eq`: in an infinite-horizon equilibrium `L_t = Leq(K_t)` (Stage 1007) and
  each type's hours are `lopt(w_t, m_i, φ_i)` (Stage 1011), at every date.
* `stationary_infEq`: the Stage 1015 stationary state, repeated, is an infinite-horizon
  equilibrium; it is the one started at `(K*, x*)`.
* `converges`: every infinite-horizon equilibrium converges to the Stage 1015 stationary state
  (Stage 1016), for `λ < 1`.
* `ramsey_limit`: with `s = s*` the limit intensity is the patient Ramsey intensity `K*_δ`, and
  the limit gross return on ownership `1 - δ + r` equals `1/β`.
* `horizon_limit`: Stage 1020's horizon-`T` equilibria converge, in the product topology, to the
  infinite-horizon equilibrium.

Status: **PARTIAL.** Existence, uniqueness and global convergence of the infinite-horizon
equilibrium are **PROVED** for the constant saving share `s` and given fractions `κ_i`, with
incomes `m_i` fixed in the hours decision. Saving is **not** derived from the households'
intertemporal problems: the economy with optimal saving (Euler equations and transversality,
Stages 995-1002 and 1011, with the saving rule consistent with the equilibrium prices) is
**OPEN**.

**Not claimed here.** That the households' consumption plans are optimal over the infinite
horizon; any transversality condition; the hours decision with dividend income; `λ = 1`
uniqueness of the stationary state (it fails: Stage 1016, Stage 1023).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace InfiniteEquilibrium
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  IntegratedStationary IntegratedStability ModifiedGoldenRule DepreciationGolden

variable {I : Type*} [Fintype I]

/-- An infinite-horizon equilibrium of the integrated economy. -/
structure InfEq (μ m φ κ : I → ℝ) (A α s δ lam : ℝ) (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) :
    Prop where
  K_pos : ∀ t, 0 < K t
  L_pos : ∀ t, 0 < L t
  hours_nonneg : ∀ t i, 0 ≤ ℓ t i
  hours : ∀ t i, HouseholdPlan.Intra (w t) (φ i) (m i + w t * ℓ t i) (ℓ t i)
  clear : ∀ t, L t = ∑ i, μ i * ℓ t i
  wage_eq : ∀ t, w t = wage A α (K t) (L t)
  rent_eq : ∀ t, r t = rent A α (K t) (L t)
  accum : ∀ t, K (t + 1) = s * output A α (K t) (L t) + (1 - δ) * K t
  issue : ∀ t, Finances δ (K t) (invest δ (K t) (K (t + 1))) (γ t)
  shares : ∀ t, x (t + 1) = stepK (γ t) lam κ (x t)
  simplex : ∀ t, Simplex (x t)

variable {μ m φ κ : I → ℝ} {A α s δ lam K0 : ℝ} {i0 : I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-- **Bridge:** for `δ < 1` the financing equation `Finances` pins the issuance rate to
`issueRate`. At `δ = 1` there is no such bridge: the equation reads `0 = invest`. -/
theorem InfEq.issue_eq_issueRate (hδ1 : δ < 1)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x)
    (t : ℕ) : γ t = issueRate δ (K t) (invest δ (K t) (K (t + 1))) :=
  (eq_issueRate_iff _ _ _ _ hδ1 (E.K_pos t)).2 (E.issue t)

/-- **An infinite-horizon equilibrium is a finite-horizon equilibrium at every horizon.** -/
theorem iff_finite :
    InfEq μ m φ κ A α s δ lam K L w r γ ℓ x ↔
      ∀ T, FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x := by
  constructor
  · intro E T
    exact
      { K_pos := fun t _ => E.K_pos t
        L_pos := fun t _ => E.L_pos t
        hours_nonneg := fun t _ => E.hours_nonneg t
        hours := fun t _ => E.hours t
        clear := fun t _ => E.clear t
        wage_eq := fun t _ => E.wage_eq t
        rent_eq := fun t _ => E.rent_eq t
        accum := fun t _ => E.accum t
        issue := fun t _ => E.issue t
        shares := fun t _ => E.shares t
        simplex := fun t _ => E.simplex t }
  · intro h
    exact
      { K_pos := fun t => (h t).K_pos t le_rfl
        L_pos := fun t => (h t).L_pos t le_rfl
        hours_nonneg := fun t => (h t).hours_nonneg t le_rfl
        hours := fun t => (h t).hours t le_rfl
        clear := fun t => (h t).clear t le_rfl
        wage_eq := fun t => (h t).wage_eq t le_rfl
        rent_eq := fun t => (h t).rent_eq t le_rfl
        accum := fun t => (h (t + 1)).accum t (Nat.lt_succ_self t)
        issue := fun t => (h (t + 1)).issue t (Nat.lt_succ_self t)
        shares := fun t => (h (t + 1)).shares t (Nat.lt_succ_self t)
        simplex := fun t => (h t).simplex t le_rfl }

/-- **Existence: the constructed path is an infinite-horizon equilibrium.** -/
theorem path_infEq [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) :
    InfEq μ m φ κ A α s δ lam (Kp μ m φ A α s δ K0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0) :=
  iff_finite.2 (path_eq H hs hδ hδ1 hl0 hl1 hκ h0 hx0)

/-- **Uniqueness: every infinite-horizon equilibrium with the same start is the constructed
path.** -/
theorem unique {x0 : I → ℝ} (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x)
    (hK0 : K 0 = K0) (hx0 : x 0 = x0) :
    K = Kp μ m φ A α s δ K0 ∧ L = Lp μ m φ A α s δ K0 ∧ w = wp μ m φ A α s δ K0 ∧
      r = rp μ m φ A α s δ K0 ∧ γ = γp μ m φ A α s δ K0 ∧ ℓ = ℓp μ m φ A α s δ K0 ∧
      x = xp μ m φ κ A α s δ lam K0 x0 := by
  have U := fun t => IntegratedFinite.unique H hδ1 (iff_finite.1 E (t + 1)) hK0 hx0
  have hU := fun t => (U t).1 t (Nat.le_succ t)
  refine ⟨funext fun t => (hU t).1, funext fun t => (hU t).2.1, funext fun t => (hU t).2.2.1,
    funext fun t => (hU t).2.2.2.1, funext fun t => (U t).2 t (Nat.lt_succ_self t),
    funext fun t => funext fun i => (hU t).2.2.2.2.1 i, funext fun t => (hU t).2.2.2.2.2⟩

/-- **Existence and uniqueness of the infinite-horizon equilibrium.** -/
theorem exists_unique [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0)
    {x0 : I → ℝ} (hx0 : Simplex x0) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      InfEq μ m φ κ A α s δ lam K L w r γ ℓ x ∧ K 0 = K0 ∧ x 0 = x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      InfEq μ m φ κ A α s δ lam K L w r γ ℓ x → K 0 = K0 → x 0 = x0 →
      InfEq μ m φ κ A α s δ lam K' L' w' r' γ' ℓ' x' → K' 0 = K0 → x' 0 = x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' := by
  refine ⟨⟨_, _, _, _, _, _, _, path_infEq H hs hδ hδ1 hl0 hl1 hκ h0 hx0, rfl, rfl⟩, ?_⟩
  intro K L w r γ K' L' w' r' γ' ℓ x ℓ' x' E hK hx E' hK' hx'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := unique H hδ1 E hK hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := unique H hδ1 E' hK' hx'
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm,
    a5.trans b5.symm, a6.trans b6.symm, a7.trans b7.symm⟩

/-- **Endogenous labour: labour is the within-period equilibrium at every date.** -/
theorem labour_eq (H : Hyp μ m φ A α i0) (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (t : ℕ) :
    L t = Leq μ m φ A α (K t) :=
  L_eq_Leq H (iff_finite.1 E t) le_rfl

theorem hours_eq (H : Hyp μ m φ A α i0) (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (t : ℕ)
    (i : I) : ℓ t i = lopt (w t) (m i) (φ i) := by
  have hw : 0 < w t := by
    rw [E.wage_eq t]
    exact (prices_pos A α _ _ H.hα H.hα1 H.hA (E.K_pos t) (E.L_pos t)).1
  exact HouseholdPlan.intra_lopt hw (H.hφ i) (E.hours_nonneg t i) (E.hours t i)

/-- **The stationary state, repeated, is an infinite-horizon equilibrium.** -/
theorem stationary_infEq {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs) :
    InfEq μ m φ κ A α s δ lam (fun _ => Ks) (fun _ => Ls) (fun _ => ws) (fun _ => rs)
      (fun _ => γs) (fun _ => ℓs) (fun _ => xs) :=
  iff_finite.2 (constant_finiteEq S)

/-- **Global convergence of the infinite-horizon equilibrium to the stationary state.** -/
theorem converges [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) :
    Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
      Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 γs) ∧
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i)) := by
  obtain ⟨hK, hL, hw, hr, hγ, -, hx⟩ := unique (K0 := K 0) (x0 := x 0) H hδ1 E rfl rfl
  rw [hK, hL, hw, hr, hγ, hx]
  exact integrated_converge H hs hδ hδ1 hl0 hl1 hκ S (E.K_pos 0) (E.simplex 0)

/-- **With the patient saving share `s*`, the limit is the patient Ramsey intensity.** -/
theorem ramsey_limit [Nonempty I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) :
    Tendsto (fun t => K t / L t) atTop (𝓝 (kstar_d α A β δ)) ∧
      Tendsto (fun t => β * (1 - δ + r t)) atTop (𝓝 1) := by
  obtain ⟨hK, hL, -, hr, -⟩ :=
    converges H (sstar_pos H.hα hβ hβ1 hδ) hδ hδ1 hl0 hl1 hκ S E
  obtain ⟨hk, -, hβr⟩ := sstar_intensity H hβ hβ1 hδ S
  refine ⟨?_, ?_⟩
  · rw [← hk]
    exact hK.div hL S.L_pos.ne'
  · have h := (tendsto_const_nhds (x := β)).mul ((tendsto_const_nhds (x := 1 - δ)).add hr)
    rwa [hβr] at h

/-- **Horizon-`T` equilibria converge to the infinite-horizon equilibrium.** -/
theorem horizon_limit (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
    {KT LT wT rT γT : ℕ → ℕ → ℝ}
    {ℓT xT : ℕ → ℕ → I → ℝ}
    (ET : ∀ T, FiniteEq μ m φ κ A α s δ lam T (KT T) (LT T) (wT T) (rT T) (γT T) (ℓT T) (xT T))
    (hK0 : ∀ T, KT T 0 = K 0) (hx0 : ∀ T, xT T 0 = x 0)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) :
    Tendsto KT atTop (𝓝 K) ∧ Tendsto LT atTop (𝓝 L) ∧ Tendsto wT atTop (𝓝 w) ∧
      Tendsto rT atTop (𝓝 r) ∧ Tendsto γT atTop (𝓝 γ) ∧ Tendsto ℓT atTop (𝓝 ℓ) ∧
      Tendsto xT atTop (𝓝 x) := by
  obtain ⟨hK, hL, hw, hr, hγ, hℓ, hx⟩ := unique (K0 := K 0) (x0 := x 0) H hδ1 E rfl rfl
  rw [hK, hL, hw, hr, hγ, hℓ, hx]
  exact HorizonLimit.horizon_limit H hδ1 ET hK0 hx0

end InfiniteEquilibrium

#print axioms InfiniteEquilibrium.InfEq.issue_eq_issueRate
#print axioms InfiniteEquilibrium.iff_finite
#print axioms InfiniteEquilibrium.path_infEq
#print axioms InfiniteEquilibrium.unique
#print axioms InfiniteEquilibrium.exists_unique
#print axioms InfiniteEquilibrium.labour_eq
#print axioms InfiniteEquilibrium.hours_eq
#print axioms InfiniteEquilibrium.stationary_infEq
#print axioms InfiniteEquilibrium.converges
#print axioms InfiniteEquilibrium.ramsey_limit
#print axioms InfiniteEquilibrium.horizon_limit
