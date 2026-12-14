/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import InfiniteEquilibrium
import InfiniteOptimal

/-!
# Non-stationary infinite-horizon equilibrium for stated classes (Stage 1038)

Stages 1021-1022 proved existence and uniqueness of infinite-horizon equilibria and convergence
to a stationary state. This stage shows, for three stated classes, that the equilibria proved
there include non-stationary ones, and adds a class with time-varying technology. Nothing about
the earlier classes is reproved.

**Class A. Constant saving share** (Stage 1021's `InfEq`, `λ < 1`, a Stage 1015 stationary
state `(K*, x*)`).

* `not_constant`: an equilibrium with `K_0 ≠ K*` has non-constant capital.
  `shares_not_constant`: one with `x_0 ≠ x*` has non-constant shares.
* `exists_nonstationary`: from every `K_0 > 0` with `K_0 ≠ K*` and every `x_0` on the simplex
  there is exactly one equilibrium, and it is non-stationary.
* `stationary_iff_start`: the unique equilibrium from `(K_0, x_0)` is constant exactly when
  `(K_0, x_0) = (K*, x*)`.

**Class B. Optimal saving with bounded, strictly concave, nondecreasing utility** (Stage 1021
supplement `InfiniteOptimal`, `β > 0`).

* `optimal_stationary_iff`: the unique optimal plan from `k` is constant exactly when `k` is a
  fixed point of the policy function `g`. `optimal_nonstationary`: from `K_0` the optimum exists,
  is unique, and is non-stationary exactly when `g(K_0) ≠ K_0`. This is a planner's optimum, not
  a decentralised equilibrium.

**Class C. Time-varying technology.** Stage 1021's economy with technology `A_t > 0` at date
`t` (`TechEq`). The date-`t` conditions use `A_t` in place of `A`.

* `capT`, `techPath`: Stage 1014's forward recursion with `A_t` gives an equilibrium from every
  `K_0 > 0` and `x_0` on the simplex. `techUnique`: it is the only one.
* `const_iff`: with `A_t = A` for all `t`, `TechEq` is Stage 1021's `InfEq`. `const_path`: the
  recursion is then Stage 1014's path.
* Only `A_t > 0` is used. Bounds `0 < a ≤ A_t ≤ b` are not needed for existence or uniqueness.

Status: **PROVED** for Classes A and C. **PARTIAL** for Class B: the optimum is characterised,
but which starts are fixed points of `g` is not computed, and the optimum is not decentralised.

**Not claimed here.** Convergence or boundedness of the time-varying-technology path. Monotone
convergence of the Class A path, or that it never reaches `K*` in finite time. Optimal saving in
the economy with endogenous labour and shares (still **OPEN**, Stage 1021). Log or CRRA utility
with `σ ≥ 1` in Class B.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace NonStationaryEquilibrium
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition EnterpriseInvest IntegratedIssuance IntegratedFinite IntegratedStationary
  InfiniteEquilibrium

variable {I : Type*} [Fintype I]
variable {μ m φ κ : I → ℝ} {A α s δ lam K0 : ℝ} {i0 : I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-! ## Class A: constant saving share -/

/-- **An equilibrium that starts away from the stationary capital is non-stationary.** -/
theorem not_constant [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (hK : K 0 ≠ Ks) : ¬ ∀ t, K t = K 0 := by
  intro hc
  have h1 := (converges H hs hδ hδ1 hl0 hl1 hκ S E).1
  have h2 : Tendsto K atTop (𝓝 (K 0)) := by
    rw [show K = fun _ => K 0 from funext hc]; exact tendsto_const_nhds
  exact hK (tendsto_nhds_unique h2 h1)

/-- **An equilibrium that starts away from the stationary split has non-constant shares.** -/
theorem shares_not_constant [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) (hx : x 0 ≠ xs) : ¬ ∀ t, x t = x 0 := by
  intro hc
  have h1 := (converges H hs hδ hδ1 hl0 hl1 hκ S E).2.2.2.2.2
  apply hx
  funext i
  have h2 : Tendsto (fun t => x t i) atTop (𝓝 (x 0 i)) := by
    simp only [hc]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 (h1 i)

/-- **Non-stationary equilibria exist, and are unique, from every start other than `K*`.** -/
theorem exists_nonstationary [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs) (h0 : 0 < K0) (hne : K0 ≠ Ks)
    {x0 : I → ℝ} (hx0 : Simplex x0) :
    InfEq μ m φ κ A α s δ lam (Kp μ m φ A α s δ K0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0) ∧
    ¬ (∀ t, Kp μ m φ A α s δ K0 t = K0) ∧
    ∀ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ' x' : ℕ → I → ℝ,
      InfEq μ m φ κ A α s δ lam K' L' w' r' γ' ℓ' x' → K' 0 = K0 → x' 0 = x0 →
        K' = Kp μ m φ A α s δ K0 := by
  have E := path_infEq H hs hδ hδ1 hl0 hl1.le hκ h0 hx0
  refine ⟨E, fun hc => not_constant H hs hδ hδ1 hl0 hl1 hκ S E hne hc, ?_⟩
  intro K' L' w' r' γ' ℓ' x' E' hK hx
  exact (unique H E' hK hx).1

/-- **The equilibrium is constant exactly when it starts at the stationary state.** -/
theorem stationary_iff_start [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (E : InfEq μ m φ κ A α s δ lam K L w r γ ℓ x) :
    ((∀ t, K t = K 0) ∧ ∀ t, x t = x 0) ↔ K 0 = Ks ∧ x 0 = xs := by
  constructor
  · rintro ⟨hK, hx⟩
    exact ⟨by_contra fun h => not_constant H hs hδ hδ1 hl0 hl1 hκ S E h hK,
      by_contra fun h => shares_not_constant H hs hδ hδ1 hl0 hl1 hκ S E h hx⟩
  · rintro ⟨hK, hx⟩
    have Es := stationary_infEq S
    obtain ⟨a1, -, -, -, -, -, a7⟩ := unique (K0 := Ks) (x0 := xs) H E hK hx
    obtain ⟨b1, -, -, -, -, -, b7⟩ := unique (K0 := Ks) (x0 := xs) H Es rfl rfl
    have e1 := a1.trans b1.symm
    have e7 := a7.trans b7.symm
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [congrFun e1 t, congrFun e1 0]
    · rw [congrFun e7 t, congrFun e7 0]

/-! ## Class B: optimal saving with bounded strictly concave utility -/

section ClassB
open InfiniteOptimal RamseyBounded
variable (P : HorizonOptimal.Model)

/-- **The optimal plan is stationary exactly at a fixed point of the policy function.** -/
theorem optimal_stationary_iff (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (hβ : 0 < P.β) (k : P.St) {p : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) :
    (∀ t, p t = k) ↔ pol P (P.proj k) = k := by
  have hf := optimal_follows_pol P hconc hmono hβ k hp hopt
  constructor
  · intro hc
    have h1 := hf 0
    rw [hc 1, hc 0] at h1
    exact h1.symm
  · intro hfix t
    induction t with
    | zero => exact hp.1
    | succ t ih => rw [hf t, ih, hfix]

/-- **From `K_0` the optimum exists, is unique, and is non-stationary exactly when
`g(K_0) ≠ K_0`.** -/
theorem optimal_nonstationary (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (hβ : 0 < P.β) :
    ∃ p ∈ feasibleInf P.α P.A P.δ P.K0,
      (∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
        valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) ∧
      (∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
        (∀ r ∈ feasibleInf P.α P.A P.δ P.K0,
          valueInf P.α P.A P.δ P.β P.u r ≤ valueInf P.α P.A P.δ P.β P.u q) → q = p) ∧
      ((¬ ∀ t, p t = P.K0) ↔ pol P (P.proj P.K0) ≠ P.K0) := by
  obtain ⟨p, hp, hopt, -, -⟩ := exists_optimal_bellman P hβ
  have hK : ((P.proj P.K0 : P.St) : ℝ) = P.K0 := by
    rw [P.proj_of_mem ⟨P.hK0, le_max_left _ _⟩]
  have hp' : p ∈ feasibleInf P.α P.A P.δ (P.proj P.K0) := by rw [hK]; exact hp
  have hopt' : ∀ q ∈ feasibleInf P.α P.A P.δ (P.proj P.K0),
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p := by
    rw [hK]; exact hopt
  refine ⟨p, hp, hopt, fun q hq hqopt => ?_, ?_⟩
  · have hq' : q ∈ feasibleInf P.α P.A P.δ (P.proj P.K0) := by rw [hK]; exact hq
    have hqopt' : ∀ r ∈ feasibleInf P.α P.A P.δ (P.proj P.K0),
        valueInf P.α P.A P.δ P.β P.u r ≤ valueInf P.α P.A P.δ P.β P.u q := by
      rw [hK]; exact hqopt
    exact optimal_unique P hconc hmono hβ _ hq' hqopt' hp' hopt'
  · have h := optimal_stationary_iff P hconc hmono hβ (P.proj P.K0) hp' hopt'
    rw [hK] at h
    exact not_congr h

end ClassB

/-! ## Class C: time-varying technology -/

/-- An infinite-horizon equilibrium with technology `A_t` at date `t`. -/
structure TechEq (μ m φ κ : I → ℝ) (A : ℕ → ℝ) (α s δ lam : ℝ) (K L w r γ : ℕ → ℝ)
    (ℓ x : ℕ → I → ℝ) : Prop where
  K_pos : ∀ t, 0 < K t
  L_pos : ∀ t, 0 < L t
  hours_nonneg : ∀ t i, 0 ≤ ℓ t i
  hours : ∀ t i, HouseholdPlan.Intra (w t) (φ i) (m i + w t * ℓ t i) (ℓ t i)
  clear : ∀ t, L t = ∑ i, μ i * ℓ t i
  wage_eq : ∀ t, w t = wage (A t) α (K t) (L t)
  rent_eq : ∀ t, r t = rent (A t) α (K t) (L t)
  accum : ∀ t, K (t + 1) = s * output (A t) α (K t) (L t) + (1 - δ) * K t
  issue : ∀ t, γ t = issueRate δ (K t) (invest δ (K t) (K (t + 1)))
  shares : ∀ t, x (t + 1) = stepK (γ t) lam κ (x t)
  simplex : ∀ t, Simplex (x t)

/-- **With constant technology, `TechEq` is Stage 1021's `InfEq`.** -/
theorem const_iff :
    TechEq μ m φ κ (fun _ => A) α s δ lam K L w r γ ℓ x ↔
      InfEq μ m φ κ A α s δ lam K L w r γ ℓ x :=
  ⟨fun E => ⟨E.K_pos, E.L_pos, E.hours_nonneg, E.hours, E.clear, E.wage_eq, E.rent_eq, E.accum,
      E.issue, E.shares, E.simplex⟩,
    fun E => ⟨E.K_pos, E.L_pos, E.hours_nonneg, E.hours, E.clear, E.wage_eq, E.rent_eq, E.accum,
      E.issue, E.shares, E.simplex⟩⟩

/-- Capital along the forward recursion with technology `A_t`. -/
def capT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => s * output (A t) α (capT μ m φ A α s δ K0 t)
        (Leq μ m φ (A t) α (capT μ m φ A α s δ K0 t)) + (1 - δ) * capT μ m φ A α s δ K0 t

def labT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  Leq μ m φ (A t) α (capT μ m φ A α s δ K0 t)

def wT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  wage (A t) α (capT μ m φ A α s δ K0 t) (labT μ m φ A α s δ K0 t)

def rT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  rent (A t) α (capT μ m φ A α s δ K0 t) (labT μ m φ A α s δ K0 t)

def ℓT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) (t : ℕ) (i : I) : ℝ :=
  lopt (wT μ m φ A α s δ K0 t) (m i) (φ i)

def γT (μ m φ : I → ℝ) (A : ℕ → ℝ) (α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  issueRate δ (capT μ m φ A α s δ K0 t)
    (invest δ (capT μ m φ A α s δ K0 t) (capT μ m φ A α s δ K0 (t + 1)))

def xT (μ m φ κ : I → ℝ) (A : ℕ → ℝ) (α s δ lam K0 : ℝ) (x0 : I → ℝ) : ℕ → I → ℝ :=
  sharePath (γT μ m φ A α s δ K0) lam κ x0

section ClassC
variable {At : ℕ → ℝ}

omit [Fintype I] in
/-- Stage 1006's hypotheses at date `t`: only the technology level changes. -/
theorem hypAt (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) (t : ℕ) : Hyp μ m φ (At t) α i0 :=
  { H with hA := hA t }

theorem capT_pos (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) (hs : 0 < s) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0) (t : ℕ) : 0 < capT μ m φ At α s δ K0 t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have hL := (Leq_spec (hypAt H hA t) ih).1
    have hY := output_pos (α := α) (hA t) ih hL
    show 0 < s * output (At t) α (capT μ m φ At α s δ K0 t)
        (Leq μ m φ (At t) α (capT μ m φ At α s δ K0 t)) + (1 - δ) * capT μ m φ At α s δ K0 t
    have : 0 ≤ (1 - δ) * capT μ m φ At α s δ K0 t := mul_nonneg (by linarith) ih.le
    nlinarith [mul_pos hs hY]

theorem wT_pos (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) (hs : 0 < s) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0) (t : ℕ) : 0 < wT μ m φ At α s δ K0 t :=
  (prices_pos _ α _ _ H.hα H.hα1 (hA t) (capT_pos H hA hs hδ1 h0 t)
    (Leq_spec (hypAt H hA t) (capT_pos H hA hs hδ1 h0 t)).1).1

theorem γT_pos (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) (hs : 0 < s) (hδ1 : δ < 1)
    (h0 : 0 < K0) (t : ℕ) : 0 < γT μ m φ At α s δ K0 t := by
  have hK := capT_pos H hA hs hδ1.le h0 t
  refine (IntegratedIssuance.rate_pos δ _ _ hδ1 hK).2 ?_
  show 0 < capT μ m φ At α s δ K0 (t + 1) - (1 - δ) * capT μ m φ At α s δ K0 t
  have hL := (Leq_spec (hypAt H hA t) hK).1
  have hY := output_pos (α := α) (hA t) hK hL
  show 0 < s * output (At t) α (capT μ m φ At α s δ K0 t)
      (Leq μ m φ (At t) α (capT μ m φ At α s δ K0 t)) + (1 - δ) * capT μ m φ At α s δ K0 t -
      (1 - δ) * capT μ m φ At α s δ K0 t
  nlinarith [mul_pos hs hY]

/-- **Existence with time-varying technology**, by the forward recursion. -/
theorem techPath [Nonempty I] (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) (hs : 0 < s)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0)
    {x0 : I → ℝ} (hx0 : Simplex x0) :
    TechEq μ m φ κ At α s δ lam (capT μ m φ At α s δ K0) (labT μ m φ At α s δ K0)
      (wT μ m φ At α s δ K0) (rT μ m φ At α s δ K0) (γT μ m φ At α s δ K0)
      (ℓT μ m φ At α s δ K0) (xT μ m φ κ At α s δ lam K0 x0) where
  K_pos t := capT_pos H hA hs hδ1.le h0 t
  L_pos t := (Leq_spec (hypAt H hA t) (capT_pos H hA hs hδ1.le h0 t)).1
  hours_nonneg t i := (lopt_mem (wT_pos H hA hs hδ1.le h0 t) (H.hm i) (H.hφ i)).1
  hours t i := HouseholdPlan.lopt_intra (wT_pos H hA hs hδ1.le h0 t) (H.hm i) (H.hφ i)
  clear t := (Leq_spec (hypAt H hA t) (capT_pos H hA hs hδ1.le h0 t)).2
  wage_eq _ := rfl
  rent_eq _ := rfl
  accum _ := rfl
  issue _ := rfl
  shares _ := rfl
  simplex t := sharePath_simplex _ lam κ x0 (fun t => (γT_pos H hA hs hδ1 h0 t).le) hl0 hl1 hκ
    hx0 t

/-- In a `TechEq`, labour is the within-period equilibrium at `A_t` and `K_t`. -/
theorem L_eq (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t)
    (E : TechEq μ m φ κ At α s δ lam K L w r γ ℓ x) (t : ℕ) :
    L t = Leq μ m φ (At t) α (K t) := by
  have hK := E.K_pos t
  have hL := E.L_pos t
  have hw : 0 < w t := by
    rw [E.wage_eq t]
    exact (prices_pos _ α _ _ H.hα H.hα1 (hA t) hK hL).1
  have hℓ : ∀ i, ℓ t i = lopt (w t) (m i) (φ i) := fun i =>
    HouseholdPlan.intra_lopt hw (H.hφ i) (E.hours_nonneg t i) (E.hours t i)
  refine Leq_eq (hypAt H hA t) hK hL ?_
  rw [← E.wage_eq t, E.clear t]
  unfold Lsup
  exact sum_congr rfl (fun i _ => by rw [hℓ i])

/-- **Uniqueness with time-varying technology.** -/
theorem techUnique (H : Hyp μ m φ A α i0) (hA : ∀ t, 0 < At t) {x0 : I → ℝ}
    (E : TechEq μ m φ κ At α s δ lam K L w r γ ℓ x) (hK0 : K 0 = K0) (hx0 : x 0 = x0) :
    K = capT μ m φ At α s δ K0 ∧ L = labT μ m φ At α s δ K0 ∧ w = wT μ m φ At α s δ K0 ∧
      r = rT μ m φ At α s δ K0 ∧ γ = γT μ m φ At α s δ K0 ∧ ℓ = ℓT μ m φ At α s δ K0 ∧
      x = xT μ m φ κ At α s δ lam K0 x0 := by
  have hK : ∀ t, K t = capT μ m φ At α s δ K0 t := by
    intro t
    induction t with
    | zero => exact hK0
    | succ t ih =>
      rw [E.accum t, L_eq H hA E t, ih]
      rfl
  have hL : ∀ t, L t = labT μ m φ At α s δ K0 t := fun t => by
    rw [L_eq H hA E t, hK t]; rfl
  have hw : ∀ t, w t = wT μ m φ At α s δ K0 t := fun t => by
    rw [E.wage_eq t, hK t, hL t]; rfl
  have hγ : ∀ t, γ t = γT μ m φ At α s δ K0 t := fun t => by
    rw [E.issue t, hK t, hK (t + 1)]; rfl
  have hx : ∀ t, x t = xT μ m φ κ At α s δ lam K0 x0 t := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih => rw [E.shares t, ih, hγ t]; rfl
  refine ⟨funext hK, funext hL, funext hw, funext fun t => ?_, funext hγ,
    funext fun t => funext fun i => ?_, funext hx⟩
  · rw [E.rent_eq t, hK t, hL t]; rfl
  · have hwp : 0 < w t := by
      rw [E.wage_eq t]
      exact (prices_pos _ α _ _ H.hα H.hα1 (hA t) (E.K_pos t) (E.L_pos t)).1
    rw [HouseholdPlan.intra_lopt hwp (H.hφ i) (E.hours_nonneg t i) (E.hours t i), hw t]
    rfl

/-- **With constant technology the recursion is Stage 1014's path.** -/
theorem const_path [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) :
    capT μ m φ (fun _ => A) α s δ K0 = Kp μ m φ A α s δ K0 :=
  (unique H (const_iff.1 (techPath H (fun _ => H.hA) hs hδ1 hl0 hl1 hκ h0 hx0)) rfl rfl).1

end ClassC

end NonStationaryEquilibrium

end

#print axioms NonStationaryEquilibrium.not_constant
#print axioms NonStationaryEquilibrium.shares_not_constant
#print axioms NonStationaryEquilibrium.exists_nonstationary
#print axioms NonStationaryEquilibrium.stationary_iff_start
#print axioms NonStationaryEquilibrium.optimal_stationary_iff
#print axioms NonStationaryEquilibrium.optimal_nonstationary
#print axioms NonStationaryEquilibrium.const_iff
#print axioms NonStationaryEquilibrium.hypAt
#print axioms NonStationaryEquilibrium.capT_pos
#print axioms NonStationaryEquilibrium.wT_pos
#print axioms NonStationaryEquilibrium.γT_pos
#print axioms NonStationaryEquilibrium.techPath
#print axioms NonStationaryEquilibrium.L_eq
#print axioms NonStationaryEquilibrium.techUnique
#print axioms NonStationaryEquilibrium.const_path
