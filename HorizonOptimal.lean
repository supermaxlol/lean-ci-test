/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
Parts adapted from LeanEconomics (https://github.com/LeanEconomics/LeanEconomics), Apache License 2.0.
-/
import Mathlib
import RamseyBounded

/-!
# The Bellman operator, the value function, and finite horizons converging to it (Stage 1020)

Setting of Stages 995-996: resources `f(K) = A K^α + (1-δ)K` with `0 ≤ α < 1`, `A > 0`,
`0 < δ ≤ 1`, start `K_0 ≥ 0`, discount `0 ≤ β < 1`, and a **bounded continuous** utility
`u : ℝ →ᵇ ℝ` (`Model`). Capital stays in `[0, M]`, `M = max(K_0, Kbar)` (Stage 996), and
`f` maps `[0, M]` into `[0, M]`. The state space is `[0, M]` (`St`); the feasible next capital
at `k` is `Γ(k) = [0, f(k)]`.

**Topology.** Value functions live in `C([0, M])`, written `[0, M] →ᵇ ℝ` (bounded continuous
functions; on the compact interval every continuous function is bounded), with the **sup norm**
`‖v‖ = sup_k |v(k)|`. This space is complete.

**Berge's maximum theorem** (adapted from LeanEconomics' `Topology/Berge.lean` and
`Topology/IccCorrespondence.lean`).

* `continuous_maxValue`: the value of `max_{y ∈ Γ x} f(x, y)` is continuous in `x` when `f` is
  continuous and `Γ` has nonempty compact values and is upper and lower hemicontinuous.
* `upperHemicontinuousAt_argmax`: the maximisers form an upper hemicontinuous correspondence.
* `continuous_of_upperHemicontinuous_singleton`: a single-valued upper hemicontinuous
  correspondence is a continuous function.
* `upperHemicontinuous_Icc`, `lowerHemicontinuous_Icc`: `x ↦ [g(x), h(x)]` with continuous
  endpoints is upper hemicontinuous, and lower hemicontinuous when `g ≤ h` everywhere. Hence
  `Γ` is a continuous correspondence.

**The Bellman operator** (structure adapted from LeanEconomics' `DynamicProgramming/Bellman.lean`
and `Blackwell.lean`).

* `bellman`: `(Tv)(k) = max_{0 ≤ k' ≤ f(k)} [u(f(k) - k') + β v(k')]`, a bounded continuous
  function of `k` by Berge.
* `norm_bellman_sub`, `contracting`: `‖Tv - Tw‖ ≤ β ‖v - w‖`, so `T` is a `β`-contraction
  (Blackwell's argument: `T` is monotone and `T(v + c) = Tv + βc`; here proved directly).
* `V`, `bellman_V`, `V_unique`: the **value function** `V` is the unique bounded continuous
  solution of `TV = V` (Banach's fixed point theorem).
* `tendsto_iterate`: value function iteration converges to `V` in the sup norm from any start.

**Finite horizons** (Stage 995's plans and values from every start `k ∈ [0, M]`, terminal
capital free).

* `value_succ`, `tail_feasible`, `cons_feasible`: a horizon-`T+1` plan is a first choice
  `k_1 ∈ Γ(k_0)` followed by a horizon-`T` plan from `k_1`, and its value is
  `u(f(k_0) - k_1) + β · (value of the rest)`.
* `iterate_isGreatest`, `horizonValue_eq`, `horizon_attained`: the horizon-`T` optimal value
  `V_T(k) = sup {Σ_{t<T} β^t u(c_t)}` is attained and equals `(T^T 0)(k)`, the `T`-th Bellman
  iterate from the zero function.
* `tendsto_horizon`, `horizon_uniform`: `V_T → V` in the sup norm, that is **uniformly on
  `[0, M]`**, as `T → ∞`.
* `horizon_rate`: `|V_T(k) - V(k)| ≤ β^T ‖u‖ / (1 - β)` for every `k` and `T`.

**The optimal policy correspondence** `policy(k) = argmax_{k' ∈ Γ(k)} [u(f(k) - k') + β V(k')]`.

* `policy_nonempty`: nonempty at every `k`.
* `policy_uhc`: upper hemicontinuous (Berge).
* `mem_policy_iff`: `k' ∈ policy(k)` iff `k' ∈ Γ(k)` and it attains `V(k)`.

Status: **PROVED** for bounded continuous `u` and `0 ≤ β < 1`.

**Not claimed here.** Anything for utility unbounded below at zero consumption (log, CRRA
with `σ ≥ 1`): `‖u‖` enters the operator's range and the rate. (Only the values of `u` on
`[0, M]` enter the problem, so a utility continuous on `[0, M]` would do after a bounded
continuous extension to `ℝ`; that extension step is not formalised here.) Convergence of the finite-horizon optimal
*plans* (only values are shown to converge). Concavity, monotonicity or differentiability of
`V`, and single-valuedness of the policy (see Stage 1021's `InfiniteOptimal`).
-/

noncomputable section
open scoped BigOperators NNReal
open Set Filter Topology BoundedContinuousFunction

namespace HorizonOptimal
open RamseyConcave RamseyFinite RamseyBounded

/-! ## Berge's maximum theorem -/

section Berge

variable {X Y : Type*}

/-- The value of the problem `max f x y` subject to `y ∈ Γ x`. -/
def maxValue (f : X → Y → ℝ) (Γ : X → Set Y) (x : X) : ℝ := sSup (f x '' Γ x)

/-- The maximisers of `f x` over `Γ x`. -/
def argmax (f : X → Y → ℝ) (Γ : X → Set Y) (x : X) : Set Y :=
  {y ∈ Γ x | IsMaxOn (f x) (Γ x) y}

theorem maxValue_le {f : X → Y → ℝ} {Γ : X → Set Y} {x : X} {c : ℝ} (hΓne : (Γ x).Nonempty)
    (h : ∀ y ∈ Γ x, f x y ≤ c) : maxValue f Γ x ≤ c :=
  csSup_le (hΓne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

variable [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y → ℝ} {Γ : X → Set Y} {x : X} {c : ℝ}

theorem continuous_fiber (hf : Continuous ↿f) (x : X) : Continuous (f x) :=
  hf.comp (Continuous.prodMk_right x)

theorem le_maxValue (hf : Continuous ↿f) (hΓc : IsCompact (Γ x)) {y : Y} (hy : y ∈ Γ x) :
    f x y ≤ maxValue f Γ x :=
  le_csSup (hΓc.bddAbove_image (continuous_fiber hf x).continuousOn) ⟨y, hy, rfl⟩

/-- A strict upper bound on the objective over the constraint set persists near the parameter
(tube lemma plus upper hemicontinuity). -/
theorem eventually_forall_lt (hf : Continuous ↿f) (hΓc : IsCompact (Γ x))
    (huhc : UpperHemicontinuousAt Γ x) (hc : ∀ y ∈ Γ x, f x y < c) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ Γ x', f x' y < c := by
  have hW : IsOpen (↿f ⁻¹' Iio c) := isOpen_Iio.preimage hf
  have hsub : ({x} : Set X) ×ˢ Γ x ⊆ ↿f ⁻¹' Iio c := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hc y hy
  obtain ⟨u, v, hu, hv, hxu, hΓv, huv⟩ := generalized_tube_lemma isCompact_singleton hΓc hW hsub
  filter_upwards [huhc.forall_isOpen v hv hΓv, hu.mem_nhds (hxu rfl)] with x' hΓ' hx'u
  intro y hy
  have hmem : (x', y) ∈ u ×ˢ v := ⟨hx'u, hΓ' hy⟩
  exact huv hmem

theorem upperSemicontinuousAt_maxValue (hf : Continuous ↿f) (hΓne : ∀ x, (Γ x).Nonempty)
    (hΓc : ∀ x, IsCompact (Γ x)) (huhc : UpperHemicontinuousAt Γ x) :
    UpperSemicontinuousAt (maxValue f Γ) x := by
  intro c hc
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  have h : ∀ y ∈ Γ x, f x y < c' := fun y hy => lt_of_le_of_lt (le_maxValue hf (hΓc x) hy) hc1
  filter_upwards [eventually_forall_lt hf (hΓc x) huhc h] with x' hx'
  exact lt_of_le_of_lt (maxValue_le (hΓne x') fun y hy => (hx' y hy).le) hc2

theorem lowerSemicontinuousAt_maxValue (hf : Continuous ↿f) (hΓne : ∀ x, (Γ x).Nonempty)
    (hΓc : ∀ x, IsCompact (Γ x)) (hlhc : LowerHemicontinuousAt Γ x) :
    LowerSemicontinuousAt (maxValue f Γ) x := by
  intro c hc
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀c⟩ := exists_lt_of_lt_csSup ((hΓne x).image _) hc
  have hW : IsOpen (↿f ⁻¹' Ioi c) := isOpen_Ioi.preimage hf
  obtain ⟨u, v, hu, hv, hxu, hy₀v, huv⟩ := isOpen_prod_iff.mp hW x y₀ hy₀c
  filter_upwards [(lowerHemicontinuousAt_iff.mp hlhc) v hv ⟨y₀, hy₀, hy₀v⟩,
    hu.mem_nhds hxu] with x' hne hx'u
  obtain ⟨y, hyΓ, hyv⟩ := hne
  have hmem : (x', y) ∈ u ×ˢ v := ⟨hx'u, hyv⟩
  exact lt_of_lt_of_le (huv hmem) (le_maxValue hf (hΓc x') hyΓ)

/-- **Berge's maximum theorem**, value half. -/
theorem continuous_maxValue (hf : Continuous ↿f) (hΓne : ∀ x, (Γ x).Nonempty)
    (hΓc : ∀ x, IsCompact (Γ x)) (huhc : UpperHemicontinuous Γ) (hlhc : LowerHemicontinuous Γ) :
    Continuous (maxValue f Γ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_order]
  exact ⟨lowerSemicontinuousAt_maxValue hf hΓne hΓc (hlhc x),
    upperSemicontinuousAt_maxValue hf hΓne hΓc (huhc x)⟩

theorem argmax_nonempty (hf : Continuous ↿f) (hΓne : (Γ x).Nonempty) (hΓc : IsCompact (Γ x)) :
    (argmax f Γ x).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := hΓc.exists_isMaxOn hΓne (continuous_fiber hf x).continuousOn
  exact ⟨y, hy, hmax⟩

theorem maxValue_eq (hf : Continuous ↿f) (hΓc : IsCompact (Γ x)) {y : Y}
    (hy : y ∈ argmax f Γ x) : maxValue f Γ x = f x y :=
  le_antisymm (maxValue_le ⟨y, hy.1⟩ fun z hz => isMaxOn_iff.mp hy.2 z hz)
    (le_maxValue hf hΓc hy.1)

theorem exists_maxValue_eq (hf : Continuous ↿f) (hΓne : (Γ x).Nonempty)
    (hΓc : IsCompact (Γ x)) :
    ∃ y ∈ Γ x, maxValue f Γ x = f x y ∧ ∀ z ∈ Γ x, f x z ≤ f x y := by
  obtain ⟨y, hy, hmax⟩ := argmax_nonempty hf hΓne hΓc
  exact ⟨y, hy, maxValue_eq hf hΓc ⟨hy, hmax⟩, fun z hz => isMaxOn_iff.mp hmax z hz⟩

/-- **Berge's maximum theorem**, maximiser half: the maximisers form an upper hemicontinuous
correspondence. -/
theorem upperHemicontinuousAt_argmax (hf : Continuous ↿f) (hΓne : ∀ x, (Γ x).Nonempty)
    (hΓc : ∀ x, IsCompact (Γ x)) (huhc : UpperHemicontinuousAt Γ x)
    (hlhc : LowerHemicontinuousAt Γ x) : UpperHemicontinuousAt (argmax f Γ) x := by
  apply UpperHemicontinuousAt.of_forall_isOpen
  intro V hV hsub
  by_cases hsubV : Γ x ⊆ V
  · filter_upwards [huhc.forall_isOpen V hV hsubV] with x' h
    exact fun y hy => h hy.1
  · obtain ⟨y', hy', hy'V⟩ := Set.not_subset.mp hsubV
    have hKc : IsCompact (Γ x ∩ Vᶜ) := (hΓc x).inter_right hV.isClosed_compl
    obtain ⟨y₁, hy₁, hmax₁⟩ :=
      hKc.exists_isMaxOn ⟨y', hy', hy'V⟩ (continuous_fiber hf x).continuousOn
    have hlt : f x y₁ < maxValue f Γ x := by
      rcases lt_or_eq_of_le (le_maxValue hf (hΓc x) hy₁.1) with h | h
      · exact h
      · refine absurd (hsub ⟨hy₁.1, isMaxOn_iff.mpr fun z hz => ?_⟩) hy₁.2
        rw [h]
        exact le_maxValue hf (hΓc x) hz
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hbound : ∀ y ∈ Γ x ∩ Vᶜ, f x y < c := fun y hy =>
      lt_of_le_of_lt (isMaxOn_iff.mp hmax₁ y hy) hc1
    filter_upwards [eventually_forall_lt hf hKc (huhc.inter hV.isClosed_compl) hbound,
      lowerSemicontinuousAt_maxValue hf hΓne hΓc hlhc c hc2] with x' h1 h2
    intro y hy
    by_contra hyV
    have hlt' : f x' y < c := h1 y ⟨hy.1, hyV⟩
    rw [← maxValue_eq hf (hΓc x') hy] at hlt'
    exact absurd h2 (not_lt.mpr hlt'.le)

/-- A single-valued upper hemicontinuous correspondence is a continuous function. -/
theorem continuous_of_upperHemicontinuous_singleton {g : X → Y}
    (huhc : UpperHemicontinuous Γ) (hsingle : ∀ x, Γ x = {g x}) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_nhds]
  intro V hV hgx
  have hsub : Γ x ⊆ V := by
    rw [hsingle x]
    simpa using hgx
  filter_upwards [huhc.forall_isOpen x V hV hsub] with x' h
  refine h ?_
  rw [hsingle x']
  rfl

end Berge

/-! ## Intervals with continuous endpoints -/

section Icc

variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ}

theorem upperHemicontinuous_Icc (hf : Continuous f) (hg : Continuous g) :
    UpperHemicontinuous fun x => Set.Icc (f x) (g x) := by
  apply UpperHemicontinuous.of_forall_isOpen
  intro x V hV hsub
  rcases le_or_gt (f x) (g x) with hle | hlt
  · obtain ⟨ε, hε, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hV hsub
    have h1 : ∀ᶠ x' in 𝓝 x, |f x' - f x| < ε / 2 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hf.tendsto x) (ε / 2) (by positivity)
    have h2 : ∀ᶠ x' in 𝓝 x, |g x' - g x| < ε / 2 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hg.tendsto x) (ε / 2) (by positivity)
    filter_upwards [h1, h2] with x' hx1 hx2
    intro z hz
    obtain ⟨hf1, hf2⟩ := abs_lt.mp hx1
    obtain ⟨hg1, hg2⟩ := abs_lt.mp hx2
    obtain ⟨hzl, hzu⟩ := hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨max (f x) (min (g x) z), ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq]
    rcases le_total z (f x) with h | h
    · rw [min_eq_right (h.trans hle), max_eq_left h, abs_lt]
      constructor <;> linarith
    · rcases le_total z (g x) with h' | h'
      · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]
        exact hε
      · rw [min_eq_left h', max_eq_right hle, abs_lt]
        constructor <;> linarith
  · have hev : ∀ᶠ x' in 𝓝 x, g x' < f x' :=
      hg.continuousAt.eventually_lt hf.continuousAt hlt
    filter_upwards [hev] with x' h
    rw [Set.Icc_eq_empty_of_lt h]
    exact Set.empty_subset V

theorem lowerHemicontinuous_Icc (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) : LowerHemicontinuous fun x => Set.Icc (f x) (g x) := by
  refine lowerHemicontinuous_iff.mpr fun x => lowerHemicontinuousAt_iff.mpr ?_
  intro V hV hne
  obtain ⟨z, hzI, hzV⟩ := hne
  have hw : Continuous fun x' => max (f x') (min (g x') z) :=
    hf.max (hg.min continuous_const)
  have hwx : max (f x) (min (g x) z) = z := by
    rw [min_eq_right hzI.2, max_eq_right hzI.1]
  have hev : ∀ᶠ x' in 𝓝 x, max (f x') (min (g x') z) ∈ V :=
    (hw.tendsto x) (hV.mem_nhds (by rw [hwx]; exact hzV))
  filter_upwards [hev] with x' hx'
  exact ⟨_, ⟨le_max_left _ _, max_le (hle x') (min_le_left _ _)⟩, hx'⟩

end Icc

/-! ## Dynamic programming identities for the plans of Stage 995 -/

theorem value_succ (α A δ β : ℝ) (u : ℝ → ℝ) (T : ℕ) (p : Fin (T + 1 + 1) → ℝ) :
    value α A δ β u (T + 1) p =
      u (fK α A δ (p 0) - p 1) + β * value α A δ β u T (Fin.tail p) := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ]
    show β ^ (i : ℕ) * β * u (fK α A δ (p i.castSucc.succ) - p i.succ.succ) = _
    simp only [Fin.tail]
    ring

theorem tail_feasible {α A δ K0 : ℝ} {T : ℕ} {p : Fin (T + 1 + 1) → ℝ}
    (hp : p ∈ feasible α A δ K0 (T + 1)) :
    Fin.tail p ∈ feasible α A δ (p 1) T ∧ 0 ≤ p 1 ∧ p 1 ≤ fK α A δ K0 := by
  obtain ⟨h0, ht⟩ := hp
  have h1 := ht 0
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, h0] at h1
  refine ⟨⟨by simp [Fin.tail], fun t => ?_⟩, h1⟩
  exact ht t.succ

theorem cons_feasible {α A δ K0 a : ℝ} {T : ℕ} {q : Fin (T + 1) → ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ fK α A δ K0) (hq : q ∈ feasible α A δ a T) :
    (Fin.cons K0 q : Fin (T + 1 + 1) → ℝ) ∈ feasible α A δ K0 (T + 1) := by
  obtain ⟨hq0, hqt⟩ := hq
  refine ⟨by simp, fun t => ?_⟩
  refine Fin.cases ?_ (fun s => ?_) t
  · simpa [hq0] using ⟨ha0, ha⟩
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    exact hqt s

/-! ## The Ramsey dynamic program on `[0, M]` -/

/-- The data of Stage 996 with a bounded continuous utility. -/
structure Model where
  α : ℝ
  A : ℝ
  δ : ℝ
  β : ℝ
  K0 : ℝ
  u : ℝ →ᵇ ℝ
  hα0 : 0 ≤ α
  hα1 : α < 1
  hA : 0 < A
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hK0 : 0 ≤ K0
  hβ0 : 0 ≤ β
  hβ1 : β < 1

namespace Model
variable (P : Model)

/-- The capital bound `M = max(K_0, Kbar)` of Stage 996. -/
def M : ℝ := max P.K0 (kbar P.α P.A P.δ)

theorem M_nonneg : 0 ≤ P.M := le_max_of_le_left P.hK0

/-- The state space `[0, M]`. -/
abbrev St : Type := Set.Icc (0 : ℝ) P.M

/-- Clamp a real number into the state space. -/
def proj (a : ℝ) : P.St := Set.projIcc 0 P.M P.M_nonneg a

theorem proj_of_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) P.M) : P.proj a = ⟨a, ha⟩ :=
  Set.projIcc_of_mem P.M_nonneg ha

theorem fK_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fK P.α P.A P.δ k := by
  have h1 : 0 ≤ P.A * k ^ P.α := mul_nonneg P.hA.le (Real.rpow_nonneg hk _)
  have h2 : 0 ≤ (1 - P.δ) * k := mul_nonneg (by linarith [P.hδ1]) hk
  unfold fK
  linarith

theorem fK_le (k : P.St) : fK P.α P.A P.δ k ≤ P.M :=
  fK_le_max P.α P.A P.δ P.K0 k P.hα0 P.hα1 P.hA P.hδ P.hδ1 k.2.1 k.2.2

/-- The feasible next-period capital: `Γ(k) = [0, f(k)]`. -/
def Γ (k : P.St) : Set ℝ := Set.Icc 0 (fK P.α P.A P.δ k)

theorem Γ_nonempty (k : P.St) : (P.Γ k).Nonempty := ⟨0, le_refl 0, P.fK_nonneg k.2.1⟩

theorem Γ_compact (k : P.St) : IsCompact (P.Γ k) := isCompact_Icc

theorem Γ_sub {k : P.St} {a : ℝ} (ha : a ∈ P.Γ k) : a ∈ Set.Icc (0 : ℝ) P.M :=
  ⟨ha.1, ha.2.trans (P.fK_le k)⟩

theorem fK_cont : Continuous fun k : P.St => fK P.α P.A P.δ k :=
  (fK_continuous P.α P.A P.δ P.hα0).comp continuous_subtype_val

theorem Γ_uhc : UpperHemicontinuous P.Γ :=
  upperHemicontinuous_Icc continuous_const P.fK_cont

theorem Γ_lhc : LowerHemicontinuous P.Γ :=
  lowerHemicontinuous_Icc continuous_const P.fK_cont fun k => P.fK_nonneg k.2.1

/-- The one-period objective: utility of consumption plus discounted continuation value. -/
def obj (v : P.St →ᵇ ℝ) (k : P.St) (a : ℝ) : ℝ :=
  P.u (fK P.α P.A P.δ k - a) + P.β * v (P.proj a)

theorem obj_continuous (v : P.St →ᵇ ℝ) : Continuous ↿(P.obj v) := by
  show Continuous fun p : P.St × ℝ => P.u (fK P.α P.A P.δ p.1 - p.2) + P.β * v (P.proj p.2)
  exact (P.u.continuous.comp ((P.fK_cont.comp continuous_fst).sub continuous_snd)).add
    (continuous_const.mul (v.continuous.comp (continuous_projIcc.comp continuous_snd)))

theorem obj_of_mem (v : P.St →ᵇ ℝ) (k : P.St) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) P.M) :
    P.obj v k a = P.u (fK P.α P.A P.δ k - a) + P.β * v ⟨a, ha⟩ := by
  rw [obj, P.proj_of_mem ha]

theorem abs_obj_le (v : P.St →ᵇ ℝ) (k : P.St) (a : ℝ) :
    |P.obj v k a| ≤ ‖P.u‖ + P.β * ‖v‖ := by
  have h₁ : |P.u (fK P.α P.A P.δ k - a)| ≤ ‖P.u‖ := by
    simpa [Real.norm_eq_abs] using P.u.norm_coe_le_norm (fK P.α P.A P.δ k - a)
  have h₂ : |v (P.proj a)| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using v.norm_coe_le_norm (P.proj a)
  have hβ := P.hβ0
  rw [abs_le] at h₁ h₂
  simp only [obj, abs_le]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h₂.1 hβ, mul_le_mul_of_nonneg_left h₂.2 hβ]

/-- The Bellman operator as a bare function. -/
def bellmanFn (v : P.St →ᵇ ℝ) (k : P.St) : ℝ := maxValue (P.obj v) P.Γ k

/-- **The Bellman operator** `(Tv)(k) = max_{0 ≤ k' ≤ f(k)} u(f(k) - k') + β v(k')` on bounded
continuous functions on `[0, M]`. Continuity of `Tv` is Berge's maximum theorem. -/
def bellman (v : P.St →ᵇ ℝ) : P.St →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (P.bellmanFn v)
    (continuous_maxValue (P.obj_continuous v) P.Γ_nonempty P.Γ_compact P.Γ_uhc P.Γ_lhc)
    (‖P.u‖ + P.β * ‖v‖) fun k => by
      rw [Real.norm_eq_abs, bellmanFn]
      obtain ⟨a, ha, heq, -⟩ := exists_maxValue_eq (P.obj_continuous v) (P.Γ_nonempty k)
        (P.Γ_compact k)
      rw [heq]
      exact P.abs_obj_le v k a

theorem bellman_apply (v : P.St →ᵇ ℝ) (k : P.St) :
    P.bellman v k = maxValue (P.obj v) P.Γ k := rfl

theorem le_bellman (v : P.St →ᵇ ℝ) (k : P.St) {a : ℝ} (ha : a ∈ P.Γ k) :
    P.obj v k a ≤ P.bellman v k :=
  le_maxValue (P.obj_continuous v) (P.Γ_compact k) ha

theorem bellman_le_add (v w : P.St →ᵇ ℝ) (k : P.St) :
    P.bellman v k ≤ P.bellman w k + P.β * ‖v - w‖ := by
  apply maxValue_le (P.Γ_nonempty k)
  intro a ha
  have h1 := P.le_bellman w k ha
  have h2 : v (P.proj a) - w (P.proj a) ≤ ‖v - w‖ := by
    have := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) (P.proj a)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact (le_abs_self _).trans this
  have h3 : P.obj v k a = P.obj w k a + P.β * (v (P.proj a) - w (P.proj a)) := by
    unfold obj; ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 P.hβ0]

/-- **The Bellman operator is a `β`-contraction in the sup norm.** (Blackwell's argument:
monotone in `v`, and adding a constant `c` to `v` adds `β c`.) -/
theorem norm_bellman_sub (v w : P.St →ᵇ ℝ) :
    ‖P.bellman v - P.bellman w‖ ≤ P.β * ‖v - w‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg P.hβ0 (norm_nonneg _))]
  intro k
  have h₁ := P.bellman_le_add v w k
  have h₂ := P.bellman_le_add w v k
  rw [norm_sub_rev w v] at h₂
  rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The discount factor as a nonnegative real. -/
def βnn : ℝ≥0 := ⟨P.β, P.hβ0⟩

theorem contracting : ContractingWith P.βnn P.bellman := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  · rw [← NNReal.coe_lt_coe]
    exact P.hβ1
  · rw [dist_eq_norm, dist_eq_norm]
    exact P.norm_bellman_sub v w

/-- **The value function**: the fixed point of the Bellman operator (Banach). -/
def V : P.St →ᵇ ℝ := ContractingWith.fixedPoint P.bellman P.contracting

/-- The value function solves the Bellman equation. -/
theorem bellman_V : P.bellman P.V = P.V := P.contracting.fixedPoint_isFixedPt

/-- The Bellman equation has no other bounded continuous solution. -/
theorem V_unique {v : P.St →ᵇ ℝ} (hv : P.bellman v = v) : v = P.V :=
  P.contracting.fixedPoint_unique hv

/-- Value function iteration converges in the sup norm from any start. -/
theorem tendsto_iterate (v : P.St →ᵇ ℝ) :
    Tendsto (fun n => P.bellman^[n] v) atTop (𝓝 P.V) :=
  P.contracting.tendsto_iterate_fixedPoint v

/-! ## Finite horizons -/

/-- The optimal value of the horizon-`T` problem of Stage 995 from start `k`. -/
def horizonValue (T : ℕ) (k : P.St) : ℝ :=
  sSup (value P.α P.A P.δ P.β P.u T '' feasible P.α P.A P.δ k T)

/-- **The `T`-th Bellman iterate from `0` is the horizon-`T` value**, and it is attained. -/
theorem iterate_isGreatest (T : ℕ) (k : P.St) :
    IsGreatest (value P.α P.A P.δ P.β P.u T '' feasible P.α P.A P.δ k T)
      ((P.bellman^[T] 0) k) := by
  induction T generalizing k with
  | zero =>
    refine ⟨⟨fun _ => (k : ℝ), ⟨rfl, fun t => t.elim0⟩, by simp [value]⟩, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    simp [value]
  | succ T ih =>
    rw [Function.iterate_succ_apply']
    set W := P.bellman^[T] 0
    constructor
    · obtain ⟨a, ha, heq, -⟩ := exists_maxValue_eq (P.obj_continuous W) (P.Γ_nonempty k)
        (P.Γ_compact k)
      have haM := P.Γ_sub ha
      obtain ⟨⟨q, hq, hqv⟩, -⟩ := ih ⟨a, haM⟩
      refine ⟨Fin.cons (k : ℝ) q, cons_feasible ha.1 ha.2 hq, ?_⟩
      rw [value_succ, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, hqv, P.bellman_apply, heq,
        P.obj_of_mem W k haM]
      simp [hq.1]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨htail, h0, h1⟩ := tail_feasible hp
      have haΓ : p 1 ∈ P.Γ k := ⟨h0, h1⟩
      have haM := P.Γ_sub haΓ
      have hle := (ih ⟨p 1, haM⟩).2 ⟨_, htail, rfl⟩
      have hb := P.le_bellman W k haΓ
      rw [P.obj_of_mem W k haM] at hb
      rw [value_succ, hp.1]
      nlinarith [mul_le_mul_of_nonneg_left hle P.hβ0]

theorem horizonValue_eq (T : ℕ) (k : P.St) :
    P.horizonValue T k = (P.bellman^[T] 0) k :=
  (P.iterate_isGreatest T k).csSup_eq

/-- The horizon-`T` optimum is attained (Stage 995 from every start in `[0, M]`). -/
theorem horizon_attained (T : ℕ) (k : P.St) :
    ∃ p ∈ feasible P.α P.A P.δ k T, value P.α P.A P.δ P.β P.u T p = P.horizonValue T k := by
  obtain ⟨⟨p, hp, hv⟩, -⟩ := P.iterate_isGreatest T k
  exact ⟨p, hp, hv.trans (P.horizonValue_eq T k).symm⟩

/-- **Horizon values converge to the value function in the sup norm.** -/
theorem tendsto_horizon :
    Tendsto (fun T => P.bellman^[T] 0) atTop (𝓝 P.V) := P.tendsto_iterate 0

/-- **Horizon values converge uniformly on `[0, M]`.** -/
theorem horizon_uniform :
    TendstoUniformly (fun T k => P.horizonValue T k) P.V atTop := by
  have h := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).1 P.tendsto_horizon
  have e : (fun T k => P.horizonValue T k) = fun T => ⇑(P.bellman^[T] 0) := by
    funext T k
    exact P.horizonValue_eq T k
  rw [e]
  exact h

theorem norm_bellman_zero : ‖P.bellman 0‖ ≤ ‖P.u‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro k
  rw [Real.norm_eq_abs, P.bellman_apply]
  obtain ⟨a, ha, heq, -⟩ := exists_maxValue_eq (P.obj_continuous 0) (P.Γ_nonempty k)
    (P.Γ_compact k)
  rw [heq]
  simpa using P.abs_obj_le 0 k a

/-- **Rate:** `|V_T(k) - V(k)| ≤ β^T ‖u‖ / (1 - β)` uniformly in `k`. -/
theorem horizon_rate (T : ℕ) (k : P.St) :
    |P.horizonValue T k - P.V k| ≤ P.β ^ T * ‖P.u‖ / (1 - P.β) := by
  have h := P.contracting.apriori_dist_iterate_fixedPoint_le 0 T
  have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := P.bellman^[T] 0) (g := P.V) k
  rw [Real.dist_eq] at h1
  rw [P.horizonValue_eq]
  have hd : dist (0 : P.St →ᵇ ℝ) (P.bellman 0) ≤ ‖P.u‖ := by
    rw [dist_comm, dist_zero_right]
    exact P.norm_bellman_zero
  have h1b : (0 : ℝ) < 1 - P.β := by linarith [P.hβ1]
  have hc : ((P.βnn : ℝ≥0) : ℝ) = P.β := rfl
  rw [hc] at h
  have hpow : 0 ≤ P.β ^ T := pow_nonneg P.hβ0 T
  calc |(P.bellman^[T] 0) k - P.V k| ≤ dist (P.bellman^[T] 0) P.V := h1
    _ ≤ dist 0 (P.bellman 0) * P.β ^ T / (1 - P.β) := h
    _ ≤ ‖P.u‖ * P.β ^ T / (1 - P.β) := by
        gcongr
    _ = P.β ^ T * ‖P.u‖ / (1 - P.β) := by ring

/-! ## The optimal policy correspondence -/

/-- The optimal policy correspondence: the maximisers in the Bellman equation for `V`. -/
def policy (k : P.St) : Set ℝ := argmax (P.obj P.V) P.Γ k

theorem policy_nonempty (k : P.St) : (P.policy k).Nonempty :=
  argmax_nonempty (P.obj_continuous P.V) (P.Γ_nonempty k) (P.Γ_compact k)

/-- **The optimal policy correspondence is upper hemicontinuous** (Berge). -/
theorem policy_uhc : UpperHemicontinuous P.policy := fun k =>
  upperHemicontinuousAt_argmax (P.obj_continuous P.V) P.Γ_nonempty P.Γ_compact
    (P.Γ_uhc k) (P.Γ_lhc k)

/-- The Bellman equation at a state, with the maximum. -/
theorem V_eq_max (k : P.St) : P.V k = maxValue (P.obj P.V) P.Γ k := by
  rw [← P.bellman_apply, P.bellman_V]

theorem V_ge (k : P.St) {a : ℝ} (ha : a ∈ P.Γ k) : P.obj P.V k a ≤ P.V k := by
  rw [P.V_eq_max]
  exact le_maxValue (P.obj_continuous P.V) (P.Γ_compact k) ha

/-- A feasible choice is optimal exactly when it attains `V`. -/
theorem mem_policy_iff (k : P.St) (a : ℝ) :
    a ∈ P.policy k ↔ a ∈ P.Γ k ∧ P.obj P.V k a = P.V k := by
  constructor
  · intro h
    exact ⟨h.1, ((P.V_eq_max k).trans (maxValue_eq (P.obj_continuous P.V) (P.Γ_compact k) h)).symm⟩
  · rintro ⟨ha, heq⟩
    exact ⟨ha, isMaxOn_iff.mpr fun b hb => heq ▸ P.V_ge k hb⟩

end Model

end HorizonOptimal

#print axioms HorizonOptimal.continuous_maxValue
#print axioms HorizonOptimal.upperHemicontinuousAt_argmax
#print axioms HorizonOptimal.continuous_of_upperHemicontinuous_singleton
#print axioms HorizonOptimal.upperHemicontinuous_Icc
#print axioms HorizonOptimal.lowerHemicontinuous_Icc
#print axioms HorizonOptimal.value_succ
#print axioms HorizonOptimal.tail_feasible
#print axioms HorizonOptimal.cons_feasible
#print axioms HorizonOptimal.Model.norm_bellman_sub
#print axioms HorizonOptimal.Model.contracting
#print axioms HorizonOptimal.Model.bellman_V
#print axioms HorizonOptimal.Model.V_unique
#print axioms HorizonOptimal.Model.tendsto_iterate
#print axioms HorizonOptimal.Model.iterate_isGreatest
#print axioms HorizonOptimal.Model.horizonValue_eq
#print axioms HorizonOptimal.Model.horizon_attained
#print axioms HorizonOptimal.Model.tendsto_horizon
#print axioms HorizonOptimal.Model.horizon_uniform
#print axioms HorizonOptimal.Model.horizon_rate
#print axioms HorizonOptimal.Model.policy_nonempty
#print axioms HorizonOptimal.Model.policy_uhc
#print axioms HorizonOptimal.Model.mem_policy_iff
