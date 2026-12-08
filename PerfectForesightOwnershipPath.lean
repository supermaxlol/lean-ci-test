import DynamicIntegratedEconomy

/-!
# Stage 869: Cross-Period Perfect-Foresight Ownership–Storage Equilibrium and Intertemporal Asset Pricing

Closes the cross-period perfect-foresight dynamics open item in `docs/ROADMAP.md` (upgrading Stage
847's myopic `DynamicIntegratedEconomy.integrated_dynamic_path`):

In Stage 847, period `t`'s integrated equilibrium was solved period by period without households
anticipating future period prices `(p_{t+1}, v_{t+1})` when choosing physical carry-over or next-period
ownership shares. Here we build the genuine **multi-period perfect-foresight ownership–storage
economy** across arbitrary finite horizons `T : ℕ` (and an infinite-horizon stationary equilibrium on
`ℕ`), with **zero interest-bearing debt and zero forward sales** — value moves across periods strictly
via physical storage `k` (carry-over rate `γ ≥ 0`) and endogenous tradable enterprise equity `θ`
(tradable float `μ ∈ (0, 1)`, founding core `1 - μ`):

1. **Finite-horizon cross-period perfect-foresight equilibrium existence
   (`perfect_foresight_equilibrium_exists`):** for arbitrary finite households `I`, enterprises `J`,
   goods `G`, horizon `T : ℕ`, continuous quasi-concave and semi-strictly quasi-concave intertemporal
   preferences `U i` over full consumption paths `Fin (T + 1) → G → ℝ`, compact convex non-negative
   enterprise output technologies `Y t j`, storage carry-over rates `γ ≥ 0`, and ownership turnover
   `μ ∈ (0, 1)`, there exists a simultaneous **unbounded** perfect-foresight equilibrium
   `(pv, c, k, θ, y)` in which:
   - every enterprise maximises spot period-`t` operating value `∑ g, p t g * y t j g` over `Y t j`
     (no cross-date price-convention distortion in firm decisions);
   - every household `i` globally maximises full intertemporal utility `U i (c i)` over ALL
     unbounded non-negative multi-period consumption, storage, and share-inheritance plans `(c', k', θ')`
     satisfying the period-by-period budgets at the actual equilibrium prices `(p_t, v_t)_{t=0}^T`;
   - every spot good market and every period's enterprise ownership market clears simultaneously
     (`∑ i, θ i t j ≤ 1`), with `v_T = 0` (terminal no-bubble condition).
2. **Exact intertemporal Euler equations and backward no-bubble equity valuation
   (`perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`,
   `backward_fundamental_equity_value`):** for any smooth concave additive intertemporal utility
   `∑ t, β^t * u t (c t)` at an interior perfect-foresight equilibrium:
   - physical storage obeys `β * γ g * u'_{t+1}(c_{t+1}) / p_{t+1,g} ≤ u'_t(c_t) / p_{t,g}` (with
     equality whenever `0 < k t g`);
   - endogenous ownership inheritance obeys
     `β * μ * (u'_{t+1}(c_{t+1}) / p_{t+1,g}) * (d_{t+1,j} + v_{t+1,j}) ≤ (u'_t(c_t) / p_{t,g}) * v_{t,j}`
     (with equality whenever `0 < θ t j`);
   - iterating interior equity Euler equations backward from `v_T = 0` proves `v_{t,j}` equals the
     exact stochastic-discount-factor present value of future enterprise dividends (zero bubbles,
     zero debt).
3. **Infinite-horizon stationary perfect-foresight equilibrium
   (`infinite_horizon_stationary_perfect_foresight`):** on `ℕ` with discount `β ∈ (0, 1)`, log utility,
   storage carry-over `β * γ ≤ 1`, tradable float `μ ∈ (0, 1]`, and enterprise dividend `D > 0`, the
   stationary share price `v* = (β * μ / (1 - β * μ)) * D` clears every period simultaneously and
   every household's stationary plan `(c*, 0, θ₀)` globally dominates EVERY feasible debt-free
   infinite-horizon consumption–storage–equity path (`c_t > 0, k_t ≥ 0, θ_t ≥ 0`) — non-negativity
   of storage and equity alone suffices with no extra transversality condition.

Not claimed: uniqueness of the general finite-horizon perfect-foresight equilibrium (multiple
equilibria already occur in static economies, Stage 870) or non-stationary infinite-horizon
existence for arbitrary non-additive preferences.
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology
open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy

namespace PerfectForesightOwnershipPath

/-! ### Part 1: Finite-horizon cross-period perfect-foresight ownership–storage equilibrium -/

section FiniteHorizonExistence

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J]

/-- Joint multi-period price space: at every period `t < T`, `(p_t, v_t) ∈ Δ(G ⊕ J)`; at terminal
period `t = Fin.last T`, `p_T ∈ Δ(G)` and `v_T = 0` (terminal no-bubble condition). -/
def PPF (T : ℕ) (G J : Type*) [Fintype G] [Fintype J] :
    Set (Fin (T + 1) × (G ⊕ J) → ℝ) :=
  {pv | pv ∈ Pset (Fin (T + 1)) (G ⊕ J) ∧ ∀ j : J, pv (Fin.last T, Sum.inr j) = 0}

/-- Spot goods price block at period `t`. -/
def pBlk {T : ℕ} (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (t : Fin (T + 1)) : G → ℝ :=
  fun g => pv (t, Sum.inl g)

/-- Enterprise ownership share price block at period `t`. -/
def vBlk {T : ℕ} (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (t : Fin (T + 1)) : J → ℝ :=
  fun j => pv (t, Sum.inr j)

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] in
lemma pBlk_cont {T : ℕ} (t : Fin (T + 1)) :
    Continuous (fun pv : Fin (T + 1) × (G ⊕ J) → ℝ => pBlk pv t) :=
  continuous_pi fun g => continuous_apply (t, Sum.inl g)

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] in
lemma vBlk_cont {T : ℕ} (t : Fin (T + 1)) :
    Continuous (fun pv : Fin (T + 1) × (G ⊕ J) → ℝ => vBlk pv t) :=
  continuous_pi fun j => continuous_apply (t, Sum.inr j)

omit [Fintype I] [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma PPF_closed (T : ℕ) : IsClosed (PPF T G J) := by
  refine Pset_closed.inter ?_
  show IsClosed {pv : Fin (T + 1) × (G ⊕ J) → ℝ | ∀ j : J, pv (Fin.last T, Sum.inr j) = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_eq (continuous_apply (Fin.last T, Sum.inr j)) continuous_const

omit [Fintype I] [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma PPF_compact (T : ℕ) : IsCompact (PPF T G J) :=
  Pset_compact.of_isClosed_subset (PPF_closed T) (fun _ h => h.1)

omit [Fintype I] [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma PPF_convex (T : ℕ) : Convex ℝ (PPF T G J) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨Pset_convex ha.1 hb.1 hα hβ hαβ, fun j => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha.2 j, hb.2 j, mul_zero, add_zero]

omit [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma PPF_nonempty (T : ℕ) : (PPF T G J).Nonempty := by
  obtain ⟨q, hq⟩ := priceSimplex_nonempty (S := G)
  refine ⟨fun s => match s.2 with | Sum.inl g => q g | Sum.inr _ => 0, ⟨fun t => ⟨?_, ?_⟩, fun _ => rfl⟩⟩
  · intro x; cases x with | inl g => exact hq.1 g | inr _ => exact le_rfl
  · show ∑ x : G ⊕ J, (match x with | Sum.inl g => q g | Sum.inr _ => (0 : ℝ)) = 1
    rw [Fintype.sum_sum_type]
    simp [hq.2]

/-- Continuous retraction onto `PPF T G J`. -/
def retrPPF (T : ℕ) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) : Fin (T + 1) × (G ⊕ J) → ℝ :=
  fun s =>
    if s.1 = Fin.last T then
      match s.2 with
      | Sum.inl g => retr (pBlk pv (Fin.last T)) g
      | Sum.inr _ => 0
    else retr (block pv s.1) s.2

omit [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma retrPPF_mem (T : ℕ) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) : retrPPF T pv ∈ PPF T G J := by
  refine ⟨fun t => ?_, fun j => by simp [retrPPF]⟩
  by_cases ht : t = Fin.last T
  · subst ht
    have hr := retr_mem (pBlk pv (Fin.last T))
    refine ⟨fun x => ?_, ?_⟩
    · cases x with
      | inl g => simp only [block, retrPPF, ite_true]; exact hr.1 g
      | inr j => simp only [block, retrPPF, ite_true]; exact le_rfl
    · show ∑ x : G ⊕ J, block (retrPPF T pv) (Fin.last T) x = 1
      rw [Fintype.sum_sum_type]
      simp only [block, retrPPF, ite_true, Finset.sum_const_zero, add_zero]
      exact hr.2
  · have hblk : block (retrPPF T pv) t = retr (block pv t) := by
      funext x; simp [block, retrPPF, ht]
    rw [hblk]
    exact retr_mem (block pv t)

omit [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma retrPPF_fix (T : ℕ) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (hpv : pv ∈ PPF T G J) :
    retrPPF T pv = pv := by
  funext ⟨t, x⟩
  by_cases ht : t = Fin.last T
  · subst ht
    cases x with
    | inl g =>
      simp only [retrPPF, ite_true]
      have hpT : pBlk pv (Fin.last T) ∈ priceSimplex G := by
        refine ⟨fun g' => (hpv.1 (Fin.last T)).1 (Sum.inl g'), ?_⟩
        have hsum := (hpv.1 (Fin.last T)).2
        rw [Fintype.sum_sum_type] at hsum
        have h0 : ∑ j : J, block pv (Fin.last T) (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ => hpv.2 j
        change ∑ g', block pv (Fin.last T) (Sum.inl g') = 1
        linarith
      exact congrFun (retr_fix _ hpT) g
    | inr j =>
      simp only [retrPPF, ite_true]
      exact (hpv.2 j).symm
  · simp only [retrPPF, ht, ite_false]
    exact congrFun (retr_fix _ (hpv.1 t)) x

omit [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma retrPPF_cont (T : ℕ) : Continuous (retrPPF (G := G) (J := J) T) := by
  refine continuous_pi fun ⟨t, x⟩ => ?_
  by_cases ht : t = Fin.last T
  · subst ht
    cases x with
    | inl g =>
      simp only [retrPPF, ite_true]
      exact (continuous_apply g).comp (retr_continuous.comp (pBlk_cont (Fin.last T)))
    | inr j =>
      simp only [retrPPF, ite_true]
      exact continuous_const
  · simp only [retrPPF, ht, ite_false]
    exact (continuous_apply x).comp (retr_continuous.comp (continuous_block t))

omit [Fintype I] [Nonempty I] [Nonempty J] [Nonempty G] in
lemma bump_PPF_mem {T : ℕ} {pv : Fin (T + 1) × (G ⊕ J) → ℝ} (hpv : pv ∈ PPF T G J)
    (t : Fin (T + 1)) (s : G ⊕ J) (hs : t = Fin.last T → ∃ g, s = Sum.inl g) :
    bump pv t s ∈ PPF T G J := by
  refine ⟨bump_mem pv hpv.1 t s, fun j => ?_⟩
  by_cases ht : t = Fin.last T
  · subst ht
    obtain ⟨g, rfl⟩ := hs rfl
    simp [bump]
  · simp [bump, Ne.symm ht, hpv.2 j]

/-- A household's full multi-period plan `(c, k, θ)`:
- `c : Fin (T + 1) → G → ℝ` consumption across all dates `0, ..., T`;
- `k : Fin T → G → ℝ` physical storage carried from date `t` to `t + 1`;
- `θ : Fin T → J → ℝ` tradable enterprise ownership share carried from date `t` to `t + 1`. -/
abbrev HHPlan (T : ℕ) (G J : Type*) :=
  (Fin (T + 1) → G → ℝ) × (Fin T → G → ℝ) × (Fin T → J → ℝ)

/-- Multi-period perfect-foresight ownership–storage economy over horizon `T : ℕ`. -/
structure PFHorizonEconomy (I J G : Type*) [Fintype I] [Fintype J] [Fintype G] (T : ℕ) where
  /-- Full intertemporal utility over the entire consumption path `Fin (T + 1) → G → ℝ`. -/
  U : I → (Fin (T + 1) → G → ℝ) → ℝ
  U_cont : ∀ i, Continuous (U i)
  U_qc : ∀ i r, Convex ℝ {c | U i c ≥ r}
  /-- Strictly positive spot endowments at every date and good. -/
  ω : I → Fin (T + 1) → G → ℝ
  ω_pos : ∀ i t g, 0 < ω i t g
  /-- Strictly positive founding ownership shares summing to `1` per enterprise. -/
  θ₀ : I → J → ℝ
  θ₀_pos : ∀ i j, 0 < θ₀ i j
  θ₀_sum : ∀ j, ∑ i, θ₀ i j = 1
  /-- Physical storage carry-over rates `γ g ≥ 0` from period `t` to `t + 1`. -/
  γ : G → ℝ
  γ_nonneg : ∀ g, 0 ≤ γ g
  /-- Tradable ownership float `μ ∈ (0, 1)` (`1 - μ` is the founding core stake). -/
  μ : ℝ
  μ_pos : 0 < μ
  μ_lt_one : μ < 1
  /-- Period-`t` enterprise output sets `Y t j ⊆ (G → ℝ)` (compact, convex, `0 ∈ Y t j`,
  non-negative operating outputs). -/
  Y : Fin (T + 1) → J → Set (G → ℝ)
  Y_compact : ∀ t j, IsCompact (Y t j)
  Y_convex : ∀ t j, Convex ℝ (Y t j)
  Y_zero : ∀ t j, (0 : G → ℝ) ∈ Y t j
  Y_nonneg : ∀ t j, ∀ y ∈ Y t j, ∀ g, 0 ≤ y g

namespace PFHorizonEconomy

variable {T : ℕ} (E : PFHorizonEconomy I J G T)

/-- Non-negative clamp of a production vector. -/
def posY (y : G → ℝ) : G → ℝ := fun g => max (y g) 0

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] in
lemma posY_eq {y : G → ℝ} (hy : ∀ g, 0 ≤ y g) : posY y = y :=
  funext fun g => max_eq_left (hy g)

/-- Aggregate state carried into the Kakutani correspondence:
`(hhPlans : I → HHPlan T G J, prod : Fin (T + 1) → J → G → ℝ)`. -/
abbrev AggState (T : ℕ) (I J G : Type*) :=
  (I → HHPlan T G J) × (Fin (T + 1) → J → G → ℝ)

/-- Household `i`'s incoming physical storage at period `t` from plan `k`. -/
def kIn (k : Fin T → G → ℝ) (t : Fin (T + 1)) (g : G) : ℝ :=
  if h : 0 < t.val then E.γ g * k ⟨t.val - 1, by omega⟩ g else 0

/-- Household `i`'s outgoing physical storage at period `t` from plan `k`. -/
def kOut (k : Fin T → G → ℝ) (t : Fin (T + 1)) (g : G) : ℝ :=
  if h : t.val < T then k ⟨t.val, h⟩ g else 0

/-- Household `i`'s outgoing share purchase at period `t` from plan `θ`. -/
def θOut (θ : Fin T → J → ℝ) (t : Fin (T + 1)) (j : J) : ℝ :=
  if h : t.val < T then θ ⟨t.val, h⟩ j else 0

/-- Household `i`'s incoming tradable share from period `t - 1`. -/
def θIn (θ : Fin T → J → ℝ) (t : Fin (T + 1)) (j : J) : ℝ :=
  if h : 0 < t.val then θ ⟨t.val - 1, by omega⟩ j else 0

/-- Effective incoming ownership share of enterprise `j` at period `t` when household `i` chose `θ`
and aggregate prior share demand is `S`. At `t = 0`, it equals `E.θ₀ i j`; at `t > 0`, it equals
`(1 - μ) * θ₀ i j + μ * (θ i (t - 1) j + θ₀ i j * max 0 (1 - S (t - 1) j))`. -/
def θEff (i : I) (θ : Fin T → J → ℝ) (S : Fin T → J → ℝ) (t : Fin (T + 1)) (j : J) : ℝ :=
  if h : 0 < t.val then
    (1 - E.μ) * E.θ₀ i j +
      E.μ * (θ ⟨t.val - 1, by omega⟩ j + E.θ₀ i j * max 0 (1 - S ⟨t.val - 1, by omega⟩ j))
  else E.θ₀ i j

/-- Linear expenditure minus endogenous carry-in value of household `i`'s own plan `x = (c, k, θ)`
at date `t`, given prices `pv` and aggregate state `a`. -/
def budLHS (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (y : Fin (T + 1) → J → G → ℝ)
    (t : Fin (T + 1)) (x : HHPlan T G J) : ℝ :=
  let r := retrPPF T pv
  let p := pBlk r t
  let v := vBlk r t
  (∑ g, p g * x.1 t g) +
    (∑ g, p g * kOut x.2.1 t g) +
    (∑ j, v j * θOut x.2.2 t j) -
    (∑ g, p g * E.kIn x.2.1 t g) -
    ∑ j, (E.μ * θIn x.2.2 t j) * (val p (posY (y t j)) + v j)

/-- Exogenous + core-stake date-`t` wealth of household `i` (strictly positive for every `pv, a`). -/
def budRHS (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : AggState T I J G)
    (t : Fin (T + 1)) : ℝ :=
  let r := retrPPF T pv
  let p := pBlk r t
  let v := vBlk r t
  let y := a.2
  let S : Fin T → J → ℝ := fun τ j => ∑ i', (a.1 i').2.2 τ j
  (∑ g, p g * E.ω i t g) +
    ∑ j, (if h : 0 < t.val then
        (1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j * max 0 (1 - S ⟨t.val - 1, by omega⟩ j)
      else E.θ₀ i j) * (val p (posY (y t j)) + v j)

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma budRHS_pos (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : AggState T I J G)
    (t : Fin (T + 1)) : 0 < E.budRHS i pv a t := by
  have hr := retrPPF_mem T pv
  set r := retrPPF T pv
  have hp_nn : ∀ g, 0 ≤ pBlk r t g := fun g => (hr.1 t).1 (Sum.inl g)
  have hv_nn : ∀ j, 0 ≤ vBlk r t j := fun j => (hr.1 t).1 (Sum.inr j)
  have hy_nn : ∀ j, 0 ≤ val (pBlk r t) (posY (a.2 t j)) := fun j =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hp_nn g) (le_max_right _ _)
  let coef : J → ℝ := fun j =>
    if h : 0 < t.val then
      (1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j * max 0 (1 - ∑ i', (a.1 i').2.2 ⟨t.val - 1, by omega⟩ j)
    else E.θ₀ i j
  have hcoef_pos : ∀ j, 0 < coef j := fun j => by
    simp only [coef]
    split_ifs with h
    · have h1 : 0 < (1 - E.μ) * E.θ₀ i j := mul_pos (sub_pos.mpr E.μ_lt_one) (E.θ₀_pos i j)
      have h2 : 0 ≤ E.μ * E.θ₀ i j *
          max (0 : ℝ) (1 - ∑ i', (a.1 i').2.2 (⟨t.val - 1, by omega⟩ : Fin T) j) :=
        mul_nonneg (mul_pos E.μ_pos (E.θ₀_pos i j)).le (le_max_left _ _)
      linarith
    · exact E.θ₀_pos i j
  have hsum_pos : 0 < (∑ g, pBlk r t g * E.ω i t g) + ∑ j, coef j * vBlk r t j := by
    have h1 := (hr.1 t).2
    rw [Fintype.sum_sum_type] at h1
    by_cases hgp : 0 < ∑ g, pBlk r t g
    · have hex : ∃ g₀ : G, 0 < pBlk r t g₀ := by
        by_contra h
        push Not at h
        have hle : ∑ g, pBlk r t g ≤ 0 := Finset.sum_nonpos fun g _ => h g
        linarith
      obtain ⟨g₀, hg₀⟩ := hex
      have hg_pos : 0 < ∑ g, pBlk r t g * E.ω i t g :=
        Finset.sum_pos' (fun g _ => mul_nonneg (hp_nn g) (E.ω_pos i t g).le)
          ⟨g₀, Finset.mem_univ g₀, mul_pos hg₀ (E.ω_pos i t g₀)⟩
      have hv_sum : 0 ≤ ∑ j, coef j * vBlk r t j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hcoef_pos j).le (hv_nn j)
      linarith
    · push Not at hgp
      have hvp : 0 < ∑ j, vBlk r t j := by
        have hgp0 : ∑ g, pBlk r t g = 0 := le_antisymm hgp (Finset.sum_nonneg fun g _ => hp_nn g)
        change ∑ g, pBlk r t g + ∑ j, vBlk r t j = 1 at h1
        linarith
      have hex : ∃ j₀ : J, 0 < vBlk r t j₀ := by
        by_contra h
        push Not at h
        have hle : ∑ j, vBlk r t j ≤ 0 := Finset.sum_nonpos fun j _ => h j
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      have hv_pos : 0 < ∑ j, coef j * vBlk r t j :=
        Finset.sum_pos' (fun j _ => mul_nonneg (hcoef_pos j).le (hv_nn j))
          ⟨j₀, Finset.mem_univ j₀, mul_pos (hcoef_pos j₀) hj₀⟩
      have hg_sum : 0 ≤ ∑ g, pBlk r t g * E.ω i t g :=
        Finset.sum_nonneg fun g _ => mul_nonneg (hp_nn g) (E.ω_pos i t g).le
      linarith
  have hdiv_nn : 0 ≤ ∑ j, coef j * val (pBlk r t) (posY (a.2 t j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hcoef_pos j).le (hy_nn j)
  have hsplit : E.budRHS i pv a t =
      (∑ g, pBlk r t g * E.ω i t g) + (∑ j, coef j * vBlk r t j) +
        ∑ j, coef j * val (pBlk r t) (posY (a.2 t j)) := by
    unfold budRHS
    simp only [r, coef, mul_add, Finset.sum_add_distrib]
    ring
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma budLHS_lin (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (y : Fin (T + 1) → J → G → ℝ)
    (t : Fin (T + 1)) (a b : HHPlan T G J) (α β : ℝ) :
    E.budLHS pv y t (α • a + β • b) = α * E.budLHS pv y t a + β * E.budLHS pv y t b := by
  unfold budLHS kOut θOut kIn θIn
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ g, pBlk (retrPPF T pv) t g * (α * a.1 t g + β * b.1 t g) =
      α * (pBlk (retrPPF T pv) t g * a.1 t g) + β * (pBlk (retrPPF T pv) t g * b.1 t g) :=
    fun g => by ring
  have h2 : ∀ g, pBlk (retrPPF T pv) t g *
      (if h : t.val < T then α * a.2.1 ⟨t.val, h⟩ g + β * b.2.1 ⟨t.val, h⟩ g else 0) =
      α * (pBlk (retrPPF T pv) t g * if h : t.val < T then a.2.1 ⟨t.val, h⟩ g else 0) +
      β * (pBlk (retrPPF T pv) t g * if h : t.val < T then b.2.1 ⟨t.val, h⟩ g else 0) :=
    fun g => by split_ifs <;> ring
  have h3 : ∀ j, vBlk (retrPPF T pv) t j *
      (if h : t.val < T then α * a.2.2 ⟨t.val, h⟩ j + β * b.2.2 ⟨t.val, h⟩ j else 0) =
      α * (vBlk (retrPPF T pv) t j * if h : t.val < T then a.2.2 ⟨t.val, h⟩ j else 0) +
      β * (vBlk (retrPPF T pv) t j * if h : t.val < T then b.2.2 ⟨t.val, h⟩ j else 0) :=
    fun j => by split_ifs <;> ring
  have h4 : ∀ g, pBlk (retrPPF T pv) t g *
      (if h : 0 < t.val then E.γ g * (α * a.2.1 ⟨t.val - 1, by omega⟩ g + β * b.2.1 ⟨t.val - 1, by omega⟩ g) else 0) =
      α * (pBlk (retrPPF T pv) t g * if h : 0 < t.val then E.γ g * a.2.1 ⟨t.val - 1, by omega⟩ g else 0) +
      β * (pBlk (retrPPF T pv) t g * if h : 0 < t.val then E.γ g * b.2.1 ⟨t.val - 1, by omega⟩ g else 0) :=
    fun g => by split_ifs <;> ring
  have h5 : ∀ j, E.μ *
      (if h : 0 < t.val then α * a.2.2 ⟨t.val - 1, by omega⟩ j + β * b.2.2 ⟨t.val - 1, by omega⟩ j else 0) *
      (val (pBlk (retrPPF T pv) t) (posY (y t j)) + vBlk (retrPPF T pv) t j) =
      α * (E.μ * (if h : 0 < t.val then a.2.2 ⟨t.val - 1, by omega⟩ j else 0) *
        (val (pBlk (retrPPF T pv) t) (posY (y t j)) + vBlk (retrPPF T pv) t j)) +
      β * (E.μ * (if h : 0 < t.val then b.2.2 ⟨t.val - 1, by omega⟩ j else 0) *
        (val (pBlk (retrPPF T pv) t) (posY (y t j)) + vBlk (retrPPF T pv) t j)) :=
    fun j => by split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_congr rfl (fun g _ => h2 g),
    Finset.sum_congr rfl (fun j _ => h3 j), Finset.sum_congr rfl (fun g _ => h4 g),
    Finset.sum_congr rfl (fun j _ => h5 j)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma budLHS_zero (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (y : Fin (T + 1) → J → G → ℝ)
    (t : Fin (T + 1)) : E.budLHS pv y t 0 = 0 := by
  have h := E.budLHS_lin pv y t 0 0 0 0
  simpa using h

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma budLHS_cont (t : Fin (T + 1)) :
    Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × (Fin (T + 1) → J → G → ℝ)) × HHPlan T G J =>
      E.budLHS pr.1.1 pr.1.2 t pr.2) := by
  unfold budLHS kOut θOut kIn θIn val posY
  have hr : Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × (Fin (T + 1) → J → G → ℝ)) × HHPlan T G J =>
      retrPPF T pr.1.1) :=
    (retrPPF_cont T).comp (continuous_fst.comp continuous_fst)
  have hp : ∀ g, Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × (Fin (T + 1) → J → G → ℝ)) × HHPlan T G J =>
      pBlk (retrPPF T pr.1.1) t g) := fun g =>
    (continuous_apply g).comp ((pBlk_cont t).comp hr)
  have hv : ∀ j, Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × (Fin (T + 1) → J → G → ℝ)) × HHPlan T G J =>
      vBlk (retrPPF T pr.1.1) t j) := fun j =>
    (continuous_apply j).comp ((vBlk_cont t).comp hr)
  refine ((((continuous_finsetSum _ fun g _ => (hp g).mul
      ((continuous_apply g).comp ((continuous_apply t).comp (continuous_fst.comp continuous_snd)))).add
    (continuous_finsetSum _ fun g _ => (hp g).mul (by
      by_cases h : t.val < T
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply g).comp ((continuous_apply (⟨t.val, h⟩ : Fin T)).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      · simp only [h, ↓reduceDIte]; exact continuous_const))).add
    (continuous_finsetSum _ fun j _ => (hv j).mul (by
      by_cases h : t.val < T
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply j).comp ((continuous_apply (⟨t.val, h⟩ : Fin T)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      · simp only [h, ↓reduceDIte]; exact continuous_const))).sub
    (continuous_finsetSum _ fun g _ => (hp g).mul (by
      by_cases h : 0 < t.val
      · simp only [h, ↓reduceDIte]
        exact continuous_const.mul ((continuous_apply g).comp
          ((continuous_apply (⟨t.val - 1, by omega⟩ : Fin T)).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      · simp only [h, ↓reduceDIte]; exact continuous_const))).sub
    (continuous_finsetSum _ fun j _ => (continuous_const.mul (by
      by_cases h : 0 < t.val
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply j).comp ((continuous_apply (⟨t.val - 1, by omega⟩ : Fin T)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      · simp only [h, ↓reduceDIte]; exact continuous_const)).mul
      ((continuous_finsetSum _ fun g _ => (hp g).mul
        (((continuous_apply g).comp ((continuous_apply j).comp
          ((continuous_apply t).comp (continuous_snd.comp continuous_fst)))).max continuous_const)).add
        (hv j)))

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma budRHS_cont (i : I) (t : Fin (T + 1)) :
    Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      E.budRHS i z.1 z.2 t) := by
  unfold budRHS val posY
  have hr : Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      retrPPF T z.1) := (retrPPF_cont T).comp continuous_fst
  have hp : ∀ g, Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      pBlk (retrPPF T z.1) t g) := fun g => (continuous_apply g).comp ((pBlk_cont t).comp hr)
  have hv : ∀ j, Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      vBlk (retrPPF T z.1) t j) := fun j => (continuous_apply j).comp ((vBlk_cont t).comp hr)
  refine (continuous_finsetSum _ fun g _ => (hp g).mul continuous_const).add
    (continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.mul ?_ ((continuous_finsetSum _ fun g _ => (hp g).mul
    (((continuous_apply g).comp ((continuous_apply j).comp
      ((continuous_apply t).comp (continuous_snd.comp continuous_snd)))).max continuous_const)).add
    (hv j))
  by_cases h : 0 < t.val
  · simp only [h, ↓reduceDIte]
    refine continuous_const.add (continuous_const.mul (continuous_const.max
      (continuous_const.sub (continuous_finsetSum _ fun i' _ =>
        (continuous_apply j).comp ((continuous_apply (⟨t.val - 1, by omega⟩ : Fin T)).comp
          (continuous_snd.comp (continuous_snd.comp
            ((continuous_apply i').comp (continuous_fst.comp continuous_snd)))))))))
  · simp only [h, ↓reduceDIte]; exact continuous_const

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma budLHS_cont_agg (t : Fin (T + 1)) :
    Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J =>
      E.budLHS pr.1.1 pr.1.2.2 t pr.2) := by
  have hproj : Continuous (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) ×
      HHPlan T G J => ((pr.1.1, pr.1.2.2), pr.2)) := by fun_prop
  simpa only [Function.comp_def] using (E.budLHS_cont t).comp hproj

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma budLHS_cont_agg_const (t : Fin (T + 1)) (x : HHPlan T G J) :
    Continuous (fun p : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      E.budLHS p.1 p.2.2 t x) := by
  have hproj : Continuous (fun p : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      ((p.1, p.2.2), x)) := by fun_prop
  simpa only [Function.comp_def] using (E.budLHS_cont t).comp hproj

/-- Compact convex choice box for one household: `c, k ∈ [0, M]` and `θ ∈ [0, 2]`. -/
def hhBox (M : ℝ) : Set (HHPlan T G J) :=
  {x | (∀ t g, 0 ≤ x.1 t g ∧ x.1 t g ≤ M) ∧
       (∀ t g, 0 ≤ x.2.1 t g ∧ x.2.1 t g ≤ M) ∧
       (∀ t j, 0 ≤ x.2.2 t j ∧ x.2.2 t j ≤ 2)}

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma hhBox_compact (M : ℝ) : IsCompact (hhBox (T := T) (G := G) (J := J) M) := by
  have h1 : IsCompact ({c : Fin (T + 1) → G → ℝ | ∀ t g, 0 ≤ c t g ∧ c t g ≤ M}) := by
    have e : {c : Fin (T + 1) → G → ℝ | ∀ t g, 0 ≤ c t g ∧ c t g ≤ M} =
        Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (0 : ℝ) M)) := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsCompact ({k : Fin T → G → ℝ | ∀ t g, 0 ≤ k t g ∧ k t g ≤ M}) := by
    have e : {k : Fin T → G → ℝ | ∀ t g, 0 ≤ k t g ∧ k t g ≤ M} =
        Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (0 : ℝ) M)) := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h3 : IsCompact ({θ : Fin T → J → ℝ | ∀ t j, 0 ≤ θ t j ∧ θ t j ≤ 2}) := by
    have e : {θ : Fin T → J → ℝ | ∀ t j, 0 ≤ θ t j ∧ θ t j ≤ 2} =
        Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (0 : ℝ) 2)) := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact h1.prod (h2.prod h3)

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] in
lemma hhBox_convex (M : ℝ) : Convex ℝ (hhBox (T := T) (G := G) (J := J) M) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨fun t g => ⟨?_, ?_⟩, fun t g => ⟨?_, ?_⟩, fun t j => ⟨?_, ?_⟩⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  · exact add_nonneg (mul_nonneg hα (ha.1 t g).1) (mul_nonneg hβ (hb.1 t g).1)
  · have h1 := mul_le_mul_of_nonneg_left (ha.1 t g).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1 t g).2 hβ
    have h3 : α * M + β * M = M := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact add_nonneg (mul_nonneg hα (ha.2.1 t g).1) (mul_nonneg hβ (hb.2.1 t g).1)
  · have h1 := mul_le_mul_of_nonneg_left (ha.2.1 t g).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.2.1 t g).2 hβ
    have h3 : α * M + β * M = M := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact add_nonneg (mul_nonneg hα (ha.2.2 t j).1) (mul_nonneg hβ (hb.2.2 t j).1)
  · have h1 := mul_le_mul_of_nonneg_left (ha.2.2 t j).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.2.2 t j).2 hβ
    linarith

/-- Household `i`'s bounded multi-period budget set given prices and aggregate state. -/
def hhBud (M : ℝ) (i : I) (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) :
    Set (HHPlan T G J) :=
  {x | x ∈ hhBox M ∧ ∀ t : Fin (T + 1), E.budLHS z.1 z.2.2 t x ≤ E.budRHS i z.1 z.2 t}

set_option maxHeartbeats 1600000 in
omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma hhBud_closed (M : ℝ) (i : I) :
    IsClosed {pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J |
      pr.2 ∈ E.hhBud M i pr.1} := by
  have hbox : IsClosed {pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J |
      pr.2 ∈ hhBox (T := T) (G := G) (J := J) M} :=
    (hhBox_compact M).isClosed.preimage continuous_snd
  have hbud : IsClosed {pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J |
      ∀ t : Fin (T + 1), E.budLHS pr.1.1 pr.1.2.2 t pr.2 ≤ E.budRHS i pr.1.1 pr.1.2 t} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_le ?_ ((E.budRHS_cont i t).comp continuous_fst)
    exact E.budLHS_cont_agg t
  exact hbox.inter hbud

set_option maxHeartbeats 1600000 in
omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma hhBud_lhc {M : ℝ} (hM : 0 ≤ M) (i : I)
    (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) (x : HHPlan T G J)
    (hx : x ∈ E.hhBud M i z)
    (q : ℕ → (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) (hq : Tendsto q atTop (𝓝 z)) :
    ∃ w : ℕ → HHPlan T G J, (∀ n, w n ∈ E.hhBud M i (q n)) ∧ Tendsto w atTop (𝓝 x) := by
  let sc : ℕ → Fin (T + 1) → ℝ := fun n t =>
    E.budRHS i (q n).1 (q n).2 t / max (max 0 (E.budLHS (q n).1 (q n).2.2 t x)) (E.budRHS i (q n).1 (q n).2 t)
  let lam : ℕ → ℝ := fun n => Finset.univ.inf' Finset.univ_nonempty (sc n)
  have hsc_pos : ∀ n t, 0 < sc n t := fun n t =>
    div_pos (E.budRHS_pos i (q n).1 (q n).2 t)
      (lt_of_lt_of_le (E.budRHS_pos i (q n).1 (q n).2 t) (le_max_right _ _))
  have hsc_le1 : ∀ n t, sc n t ≤ 1 := fun n t =>
    div_le_one_of_le₀ (le_max_right _ _)
      (lt_of_lt_of_le (E.budRHS_pos i (q n).1 (q n).2 t) (le_max_right _ _)).le
  have hlam_nn : ∀ n, 0 ≤ lam n := fun n => by
    rw [Finset.le_inf'_iff]; intro t _; exact (hsc_pos n t).le
  have hlam_le1 : ∀ n, lam n ≤ 1 := fun n =>
    (Finset.inf'_le (sc n) (Finset.mem_univ (0 : Fin (T + 1)))).trans (hsc_le1 n 0)
  have hlam_tend : Tendsto lam atTop (𝓝 1) := by
    have hsc_tend : ∀ t : Fin (T + 1), Tendsto (fun n => sc n t) atTop (𝓝 1) := fun t => by
      have hR : Tendsto (fun n => E.budRHS i (q n).1 (q n).2 t) atTop (𝓝 (E.budRHS i z.1 z.2 t)) :=
        ((E.budRHS_cont i t).tendsto z).comp hq
      have hL : Tendsto (fun n => E.budLHS (q n).1 (q n).2.2 t x) atTop (𝓝 (E.budLHS z.1 z.2.2 t x)) := by
        exact ((E.budLHS_cont_agg_const t x).tendsto z).comp hq
      have hden_lim : max (max 0 (E.budLHS z.1 z.2.2 t x)) (E.budRHS i z.1 z.2 t) =
          E.budRHS i z.1 z.2 t :=
        max_eq_right (max_le (E.budRHS_pos i z.1 z.2 t).le (hx.2 t))
      have hdiv := hR.div (((tendsto_const_nhds (x := (0 : ℝ))).max hL).max hR)
        (by rw [hden_lim]; exact (E.budRHS_pos i z.1 z.2 t).ne')
      rw [hden_lim, div_self (E.budRHS_pos i z.1 z.2 t).ne'] at hdiv
      exact hdiv
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hN : ∀ t : Fin (T + 1), ∃ N : ℕ, ∀ n ≥ N, |sc n t - 1| < ε := fun t => by
      have ht := Metric.tendsto_atTop.mp (hsc_tend t) ε hε
      simpa [Real.dist_eq] using ht
    choose N hN using hN
    refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hlam_le1 n))]
    have hgt : 1 - ε < lam n := by
      rw [Finset.lt_inf'_iff]
      intro t _
      have hnt := hN t n (le_trans (Finset.le_sup (Finset.mem_univ t)) hn)
      linarith [(abs_lt.mp hnt).1]
    linarith
  refine ⟨fun n => lam n • x, fun n => ⟨?_, fun t => ?_⟩, ?_⟩
  · dsimp only
    have h0 : (0 : HHPlan T G J) ∈ hhBox (T := T) (G := G) (J := J) M :=
      ⟨fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, by norm_num⟩⟩
    have e : lam n • x = (1 - lam n) • (0 : HHPlan T G J) + lam n • x := by simp
    rw [e]
    exact hhBox_convex M h0 hx.1 (sub_nonneg.mpr (hlam_le1 n)) (hlam_nn n) (by ring)
  · have hlin : E.budLHS (q n).1 (q n).2.2 t (lam n • x) = lam n * E.budLHS (q n).1 (q n).2.2 t x := by
      have h := E.budLHS_lin (q n).1 (q n).2.2 t x 0 (lam n) 0
      simpa [E.budLHS_zero] using h
    rw [hlin]
    rcases le_or_gt (E.budLHS (q n).1 (q n).2.2 t x) 0 with hle | hgt
    · exact (mul_nonpos_of_nonneg_of_nonpos (hlam_nn n) hle).trans (E.budRHS_pos i _ _ t).le
    · have hle_sc : lam n ≤ sc n t := Finset.inf'_le (sc n) (Finset.mem_univ t)
      have h1 : lam n * E.budLHS (q n).1 (q n).2.2 t x ≤ sc n t * E.budLHS (q n).1 (q n).2.2 t x :=
        mul_le_mul_of_nonneg_right hle_sc hgt.le
      have hden_pos : 0 < max (max 0 (E.budLHS (q n).1 (q n).2.2 t x)) (E.budRHS i (q n).1 (q n).2 t) :=
        lt_of_lt_of_le (E.budRHS_pos i _ _ t) (le_max_right _ _)
      have hL_le : E.budLHS (q n).1 (q n).2.2 t x ≤
          max (max 0 (E.budLHS (q n).1 (q n).2.2 t x)) (E.budRHS i (q n).1 (q n).2 t) :=
        (le_max_right 0 _).trans (le_max_left _ _)
      have h2 : sc n t * E.budLHS (q n).1 (q n).2.2 t x ≤ E.budRHS i (q n).1 (q n).2 t := by
        simp only [sc]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        exact mul_le_mul_of_nonneg_left hL_le (E.budRHS_pos i _ _ t).le
      exact h1.trans h2
  · simpa using hlam_tend.smul_const x

/-- Household `i`'s optimal multi-period plan correspondence. -/
def hhDem (M : ℝ) (i : I) (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) :
    Set (HHPlan T G J) :=
  argmax (fun pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J => E.U i pr.2.1)
    (E.hhBud M i) z

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma hhDem_closed {M : ℝ} (hM : 0 ≤ M) (i : I) :
    IsClosed {pr : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × HHPlan T G J |
      pr.2 ∈ E.hhDem M i pr.1} :=
  argmax_closedGraph _ ((E.U_cont i).comp (continuous_fst.comp continuous_snd)) _
    (E.hhBud_closed M i) (E.hhBud_lhc hM i)

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
lemma hhDem_nonempty {M : ℝ} (hM : 0 ≤ M) (i : I)
    (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) : (E.hhDem M i z).Nonempty := by
  have hcl : IsClosed (E.hhBud M i z) :=
    (E.hhBud_closed M i).preimage (continuous_const.prodMk continuous_id)
  have hcmp : IsCompact (E.hhBud M i z) :=
    (hhBox_compact M).of_isClosed_subset hcl (fun _ hx => hx.1)
  have hne : (E.hhBud M i z).Nonempty :=
    ⟨0, ⟨fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, by norm_num⟩⟩,
      fun t => by rw [E.budLHS_zero]; exact (E.budRHS_pos i z.1 z.2 t).le⟩
  exact argmax_nonempty _ _ z hcmp hne ((E.U_cont i).comp continuous_fst)

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma hhDem_convex (M : ℝ) (i : I)
    (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) : Convex ℝ (E.hhDem M i z) := by
  apply argmax_convex
  intro r a ha b hb α β hα hβ hαβ
  refine ⟨⟨hhBox_convex M ha.1.1 hb.1.1 hα hβ hαβ, fun t => ?_⟩, ?_⟩
  · rw [E.budLHS_lin]
    have h1 := mul_le_mul_of_nonneg_left (ha.1.2 t) hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1.2 t) hβ
    have h3 : α * E.budRHS i z.1 z.2 t + β * E.budRHS i z.1 z.2 t = E.budRHS i z.1 z.2 t := by
      rw [← add_mul, hαβ, one_mul]
    linarith
  · exact E.U_qc i r ha.2 hb.2 hα hβ hαβ

/-- Aggregate net excess demand on `Fin (T + 1) × (G ⊕ J)`. -/
def pfNet (a : AggState T I J G) (s : Fin (T + 1) × (G ⊕ J)) : ℝ :=
  match s.2 with
  | Sum.inl g =>
    (∑ i, (a.1 i).1 s.1 g) + (∑ i, kOut (a.1 i).2.1 s.1 g) -
      (∑ i, E.ω i s.1 g) - (∑ i, E.kIn (a.1 i).2.1 s.1 g) - ∑ j, a.2 s.1 j g
  | Sum.inr j =>
    if h : s.1.val < T then (∑ i, (a.1 i).2.2 ⟨s.1.val, h⟩ j) - 1 else 0

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
lemma pfNet_cont : Continuous (E.pfNet) := by
  refine continuous_pi fun ⟨t, x⟩ => ?_
  cases x with
  | inl g =>
    dsimp only [pfNet]
    have h1 : Continuous (fun a : AggState T I J G => ∑ i, (a.1 i).1 t g) := by fun_prop
    have h2 : Continuous (fun a : AggState T I J G => ∑ i, kOut (a.1 i).2.1 t g) := by
      unfold kOut
      by_cases h : t.val < T
      · simp only [h, ↓reduceDIte]; fun_prop
      · simp only [h, ↓reduceDIte]; fun_prop
    have h3 : Continuous (fun _ : AggState T I J G => ∑ i, E.ω i t g) := continuous_const
    have h4 : Continuous (fun a : AggState T I J G => ∑ i, E.kIn (a.1 i).2.1 t g) := by
      unfold kIn
      by_cases h : 0 < t.val
      · simp only [h, ↓reduceDIte]; fun_prop
      · simp only [h, ↓reduceDIte]; fun_prop
    have h5 : Continuous (fun a : AggState T I J G => ∑ j, a.2 t j g) := by fun_prop
    exact (((h1.add h2).sub h3).sub h4).sub h5
  | inr j =>
    dsimp only [pfNet]
    by_cases h : t.val < T
    · simp only [h, ↓reduceDIte]; fun_prop
    · simp only [h, ↓reduceDIte]; fun_prop

/-- Compact convex aggregate box for `(hhPlans, prod)`. -/
def aggBox (M : ℝ) : Set (AggState T I J G) :=
  {h | ∀ i, h i ∈ hhBox M} ×ˢ {y | ∀ t j, y t j ∈ E.Y t j}

/-- Joint best-response correspondence for households and enterprises. -/
def pfΓ (M : ℝ) (z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) : Set (AggState T I J G) :=
  {h | ∀ i, h i ∈ E.hhDem M i z} ×ˢ
    {y | ∀ t j, y t j ∈ supply (E.Y t j) (pBlk (retrPPF T z.1) t)}

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
private lemma pfΓ_closed {M : ℝ} (hM : 0 ≤ M) :
    IsClosed {w : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × AggState T I J G |
      w.2 ∈ E.pfΓ M w.1} := by
  have h1 : IsClosed {w : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × AggState T I J G |
      ∀ i, w.2.1 i ∈ E.hhDem M i w.1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i =>
      (E.hhDem_closed hM i).preimage
        (f := fun w : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × AggState T I J G =>
          (w.1, w.2.1 i))
        (continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have h2 : IsClosed {w : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × AggState T I J G |
      ∀ t j, w.2.2 t j ∈ supply (E.Y t j) (pBlk (retrPPF T w.1.1) t)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun j =>
      (supply_closedGraph (E.Y t j) (E.Y_compact t j).isClosed).preimage
        (f := fun w : ((Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G) × AggState T I J G =>
          (pBlk (retrPPF T w.1.1) t, w.2.2 t j))
        (((pBlk_cont t).comp ((retrPPF_cont T).comp (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_apply j).comp ((continuous_apply t).comp (continuous_snd.comp continuous_snd))))
  exact h1.inter h2

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
private lemma pf_walras_zero {pv : Fin (T + 1) × (G ⊕ J) → ℝ} (hpv : pv ∈ PPF T G J)
    (hret : retrPPF T pv = pv) {a : AggState T I J G}
    (hposY : ∀ t j, posY (a.2 t j) = a.2 t j)
    (hbud : ∀ i, E.budLHS pv a.2 ⟨0, Nat.zero_lt_succ T⟩ (a.1 i) ≤
      E.budRHS i pv a ⟨0, Nat.zero_lt_succ T⟩) :
    vd pv ⟨0, Nat.zero_lt_succ T⟩ (E.pfNet a) ≤ 0 := by
  let t0 : Fin (T + 1) := ⟨0, Nat.zero_lt_succ T⟩
  let hh := a.1
  let y := a.2
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbud i
  unfold budLHS budRHS at hsum
  simp only [hret, hposY] at hsum
  have hkIn0 : ∀ i g, E.kIn (hh i).2.1 t0 g = 0 := fun _ _ => by simp [kIn, t0]
  have hθIn0 : ∀ i j, θIn (hh i).2.2 t0 j = 0 := fun _ _ => by simp [θIn, t0]
  have hval0 : vd pv t0 (E.pfNet a) =
      (∑ g, pBlk pv t0 g * ((∑ i, (hh i).1 t0 g) + (∑ i, kOut (hh i).2.1 t0 g) -
        (∑ i, E.ω i t0 g) - ∑ j, y t0 j g)) +
      ∑ j, vBlk pv t0 j * ((∑ i, θOut (hh i).2.2 t0 j) - (if t0.val < T then 1 else 0)) := by
    unfold vd
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      simp only [pfNet, pBlk, hkIn0, Finset.sum_const_zero, sub_zero, hh, y]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pfNet, vBlk, θOut, hh]
      by_cases hlt : t0.val < T <;> simp [hlt]
  have hLHS_sum : ∑ i, ((∑ g, pBlk pv t0 g * (hh i).1 t0 g) +
      (∑ g, pBlk pv t0 g * kOut (hh i).2.1 t0 g) +
      (∑ j, vBlk pv t0 j * θOut (hh i).2.2 t0 j)) =
      (∑ g, pBlk pv t0 g * ∑ i, (hh i).1 t0 g) +
      (∑ g, pBlk pv t0 g * ∑ i, kOut (hh i).2.1 t0 g) +
      (∑ j, vBlk pv t0 j * ∑ i, θOut (hh i).2.2 t0 j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i g => pBlk pv t0 g * (hh i).1 t0 g),
      Finset.sum_comm (f := fun i g => pBlk pv t0 g * kOut (hh i).2.1 t0 g),
      Finset.sum_comm (f := fun i j => vBlk pv t0 j * θOut (hh i).2.2 t0 j)]
  have hRHS_sum : ∑ i, ((∑ g, pBlk pv t0 g * E.ω i t0 g) +
      ∑ j, E.θ₀ i j * (val (pBlk pv t0) (y t0 j) + vBlk pv t0 j)) =
      (∑ g, pBlk pv t0 g * ∑ i, E.ω i t0 g) +
      (∑ g, pBlk pv t0 g * ∑ j, y t0 j g) +
      ∑ j, vBlk pv t0 j := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, ∑ g, pBlk pv t0 g * E.ω i t0 g = ∑ g, pBlk pv t0 g * ∑ i, E.ω i t0 g := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    have h2 : ∑ i, ∑ j, E.θ₀ i j * (val (pBlk pv t0) (y t0 j) + vBlk pv t0 j) =
        (∑ j, val (pBlk pv t0) (y t0 j)) + ∑ j, vBlk pv t0 j := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, E.θ₀_sum j, one_mul]
    have h3 : ∑ j, val (pBlk pv t0) (y t0 j) = ∑ g, pBlk pv t0 g * ∑ j, y t0 j g := by
      unfold val; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2, h3]; ring
  have hvT0 : ∑ j, vBlk pv t0 j * (if t0.val < T then (1 : ℝ) else 0) = ∑ j, vBlk pv t0 j := by
    by_cases hlt : t0.val < T
    · simp [hlt]
    · simp only [t0] at hlt
      have hlast : t0 = Fin.last T := Fin.ext (by simp only [t0, Fin.val_last]; omega)
      rw [hlast]
      simp only [Fin.val_last, lt_irrefl, ite_false, mul_zero, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun j _ => hpv.2 j).symm
  simp only [hkIn0, hθIn0, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, t0,
    lt_irrefl, ↓reduceDIte, hh] at hsum
  change ∑ i, ((∑ g, pBlk pv t0 g * (hh i).1 t0 g) +
      (∑ g, pBlk pv t0 g * kOut (hh i).2.1 t0 g) +
      (∑ j, vBlk pv t0 j * θOut (hh i).2.2 t0 j)) ≤
    ∑ i, ((∑ g, pBlk pv t0 g * E.ω i t0 g) +
      ∑ j, E.θ₀ i j * (val (pBlk pv t0) (y t0 j) + vBlk pv t0 j)) at hsum
  rw [hLHS_sum, hRHS_sum] at hsum
  change vd pv t0 (E.pfNet a) ≤ 0
  rw [hval0]
  have heq1 : ∑ g, pBlk pv t0 g * ((∑ i, (hh i).1 t0 g) + (∑ i, kOut (hh i).2.1 t0 g) -
        (∑ i, E.ω i t0 g) - ∑ j, y t0 j g) =
      (∑ g, pBlk pv t0 g * ∑ i, (hh i).1 t0 g) +
      (∑ g, pBlk pv t0 g * ∑ i, kOut (hh i).2.1 t0 g) -
      (∑ g, pBlk pv t0 g * ∑ i, E.ω i t0 g) -
      (∑ g, pBlk pv t0 g * ∑ j, y t0 j g) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have heq2 : ∑ j, vBlk pv t0 j * ((∑ i, θOut (hh i).2.2 t0 j) - (if t0.val < T then 1 else 0)) =
      (∑ j, vBlk pv t0 j * ∑ i, θOut (hh i).2.2 t0 j) - ∑ j, vBlk pv t0 j := by
    simp only [mul_sub, Finset.sum_sub_distrib, hvT0]
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
private lemma pf_walras_succ {pv : Fin (T + 1) × (G ⊕ J) → ℝ} (hpv : pv ∈ PPF T G J)
    (hret : retrPPF T pv = pv) {a : AggState T I J G}
    (hposY : ∀ t j, posY (a.2 t j) = a.2 t j)
    {m : ℕ} (hm1 : m + 1 ≤ T)
    (hprev_θ : ∀ j : J, ∑ i, (a.1 i).2.2 ⟨m, Nat.lt_of_succ_le hm1⟩ j ≤ 1)
    (hbud : ∀ i, E.budLHS pv a.2 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ (a.1 i) ≤
      E.budRHS i pv a ⟨m + 1, Nat.lt_succ_of_le hm1⟩) :
    vd pv ⟨m + 1, Nat.lt_succ_of_le hm1⟩ (E.pfNet a) ≤ 0 := by
  have hm_lt : m < T := Nat.lt_of_succ_le hm1
  let tm : Fin (T + 1) := ⟨m + 1, Nat.lt_succ_of_le hm1⟩
  let hh := a.1
  let y := a.2
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbud i
  unfold budLHS budRHS at hsum
  simp only [hret, hposY] at hsum
  have htm_pos : 0 < tm.val := Nat.succ_pos m
  have hidx : (⟨tm.val - 1, by omega⟩ : Fin T) = ⟨m, hm_lt⟩ := Fin.ext (Nat.succ_sub_one m)
  have hmax0 : ∀ j : J, max (0 : ℝ) (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j) =
      1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j := fun j =>
    max_eq_right (sub_nonneg.mpr (hprev_θ j))
  have hθsum_eq : ∀ j : J,
      (∑ i, E.μ * θIn (hh i).2.2 tm j) +
        (∑ i, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
          max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j))) = 1 := fun j => by
    have h1 : ∑ i, E.μ * θIn (hh i).2.2 tm j = E.μ * ∑ i, (hh i).2.2 ⟨m, hm_lt⟩ j := by
      rw [← Finset.mul_sum]
      congr 1
    have h2 : ∑ i, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
          max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j)) =
        (1 - E.μ) + E.μ * (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, E.θ₀_sum j, mul_one, hmax0 j]
      have h3 : ∑ i, E.μ * E.θ₀ i j * (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j) =
          E.μ * (∑ i, E.θ₀ i j) * (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h3, E.θ₀_sum j, mul_one]
    rw [h1, h2]; ring
  have hvalm : vd pv tm (E.pfNet a) =
      (∑ g, pBlk pv tm g * ((∑ i, (hh i).1 tm g) + (∑ i, kOut (hh i).2.1 tm g) -
        (∑ i, E.ω i tm g) - (∑ i, E.kIn (hh i).2.1 tm g) - ∑ j, y tm j g)) +
      ∑ j, vBlk pv tm j * ((∑ i, θOut (hh i).2.2 tm j) - (if tm.val < T then 1 else 0)) := by
    unfold vd
    rw [Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pfNet, vBlk, θOut, hh]
    by_cases hlt : tm.val < T <;> simp [hlt]
  have hvT0 : ∑ j, vBlk pv tm j * (if tm.val < T then (1 : ℝ) else 0) = ∑ j, vBlk pv tm j := by
    by_cases hlt : tm.val < T
    · simp [hlt]
    · simp only [tm] at hlt
      have hlast : tm = Fin.last T := Fin.ext (by simp only [tm, Fin.val_last]; omega)
      rw [hlast]
      simp only [Fin.val_last, lt_irrefl, ite_false, mul_zero, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun j _ => hpv.2 j).symm
  have hmove : (∑ g, pBlk pv tm g * ∑ i, (hh i).1 tm g) +
      (∑ g, pBlk pv tm g * ∑ i, kOut (hh i).2.1 tm g) +
      (∑ j, vBlk pv tm j * ∑ i, θOut (hh i).2.2 tm j) -
      (∑ g, pBlk pv tm g * ∑ i, E.kIn (hh i).2.1 tm g) ≤
      (∑ g, pBlk pv tm g * ∑ i, E.ω i tm g) +
      (∑ g, pBlk pv tm g * ∑ j, y tm j g) + ∑ j, vBlk pv tm j := by
    have hL : ∑ i, ((∑ g, pBlk pv tm g * (hh i).1 tm g) +
        (∑ g, pBlk pv tm g * kOut (hh i).2.1 tm g) +
        (∑ j, vBlk pv tm j * θOut (hh i).2.2 tm j) -
        (∑ g, pBlk pv tm g * E.kIn (hh i).2.1 tm g) -
        ∑ j, E.μ * θIn (hh i).2.2 tm j * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) =
      (∑ g, pBlk pv tm g * ∑ i, (hh i).1 tm g) +
      (∑ g, pBlk pv tm g * ∑ i, kOut (hh i).2.1 tm g) +
      (∑ j, vBlk pv tm j * ∑ i, θOut (hh i).2.2 tm j) -
      (∑ g, pBlk pv tm g * ∑ i, E.kIn (hh i).2.1 tm g) -
      ∑ j, (∑ i, E.μ * θIn (hh i).2.2 tm j) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i g => pBlk pv tm g * (hh i).1 tm g),
        Finset.sum_comm (f := fun i g => pBlk pv tm g * kOut (hh i).2.1 tm g),
        Finset.sum_comm (f := fun i j => vBlk pv tm j * θOut (hh i).2.2 tm j),
        Finset.sum_comm (f := fun i g => pBlk pv tm g * E.kIn (hh i).2.1 tm g),
        Finset.sum_comm (f := fun i j => E.μ * θIn (hh i).2.2 tm j * (val (pBlk pv tm) (y tm j) + vBlk pv tm j))]
    have hR : ∑ i, ((∑ g, pBlk pv tm g * E.ω i tm g) +
        ∑ j, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
          max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j)) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) =
      (∑ g, pBlk pv tm g * ∑ i, E.ω i tm g) +
      ∑ j, (∑ i, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
        max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j))) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have hY_comb : (∑ j, (∑ i, E.μ * θIn (hh i).2.2 tm j) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) +
        (∑ j, (∑ i, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
          max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j))) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) =
        (∑ g, pBlk pv tm g * ∑ j, y tm j g) + ∑ j, vBlk pv tm j := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j, (∑ i, E.μ * θIn (hh i).2.2 tm j) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j) +
          (∑ i, ((1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j *
            max 0 (1 - ∑ i', (hh i').2.2 ⟨m, hm_lt⟩ j))) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j) =
          val (pBlk pv tm) (y tm j) + vBlk pv tm j := fun j => by
        rw [← add_mul, hθsum_eq j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
      congr 1
      unfold val; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    change ∑ i, ((∑ g, pBlk pv tm g * (hh i).1 tm g) +
        (∑ g, pBlk pv tm g * kOut (hh i).2.1 tm g) +
        (∑ j, vBlk pv tm j * θOut (hh i).2.2 tm j) -
        (∑ g, pBlk pv tm g * E.kIn (hh i).2.1 tm g) -
        ∑ j, E.μ * θIn (hh i).2.2 tm j * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) ≤
      ∑ i, ((∑ g, pBlk pv tm g * E.ω i tm g) +
        ∑ j, (if h : 0 < tm.val then
          (1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j * max 0 (1 - ∑ i', (hh i').2.2 ⟨tm.val - 1, by omega⟩ j)
        else E.θ₀ i j) * (val (pBlk pv tm) (y tm j) + vBlk pv tm j)) at hsum
    simp only [htm_pos, ↓reduceDIte, hidx] at hsum
    rw [hL, hR] at hsum
    linarith
  change vd pv tm (E.pfNet a) ≤ 0
  rw [hvalm]
  have heq1 : ∑ g, pBlk pv tm g * ((∑ i, (hh i).1 tm g) + (∑ i, kOut (hh i).2.1 tm g) -
        (∑ i, E.ω i tm g) - (∑ i, E.kIn (hh i).2.1 tm g) - ∑ j, y tm j g) =
      (∑ g, pBlk pv tm g * ∑ i, (hh i).1 tm g) +
      (∑ g, pBlk pv tm g * ∑ i, kOut (hh i).2.1 tm g) -
      (∑ g, pBlk pv tm g * ∑ i, E.ω i tm g) -
      (∑ g, pBlk pv tm g * ∑ i, E.kIn (hh i).2.1 tm g) -
      (∑ g, pBlk pv tm g * ∑ j, y tm j g) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have heq2 : ∑ j, vBlk pv tm j * ((∑ i, θOut (hh i).2.2 tm j) - (if tm.val < T then 1 else 0)) =
      (∑ j, vBlk pv tm j * ∑ i, θOut (hh i).2.2 tm j) - ∑ j, vBlk pv tm j := by
    simp only [mul_sub, Finset.sum_sub_distrib, hvT0]
  linarith

omit [Nonempty I] [Nonempty J] in
/-- **Bounded multi-period perfect-foresight equilibrium existence** (via `SequentialEconomy.joint_gnd`). -/
theorem pf_bounded {M : ℝ} (hM : 0 ≤ M) :
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      -- Enterprises maximise period-t operating value
      (∀ t j, y t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      -- Households optimise full intertemporal utility on period-by-period budgets (within hhBox M)
      (∀ i, hh i ∈ E.hhBud M i (pv, (hh, y)) ∧
        ∀ x' ∈ E.hhBud M i (pv, (hh, y)), E.U i x'.1 ≤ E.U i (hh i).1) ∧
      -- All spot goods markets clear at every period t
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      -- All enterprise share inheritance markets clear at every transition t < T
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) := by
  have hKc : Convex ℝ (E.aggBox M) :=
    Convex.prod (fun _ ha _ hb _ _ hα hβ hαβ i => hhBox_convex M (ha i) (hb i) hα hβ hαβ)
      (fun _ ha _ hb _ _ hα hβ hαβ t j => E.Y_convex t j (ha t j) (hb t j) hα hβ hαβ)
  have hKk : IsCompact (E.aggBox M) := by
    refine IsCompact.prod ?_ ?_
    · have e : {h : I → HHPlan T G J | ∀ i, h i ∈ hhBox M} =
          Set.univ.pi (fun _ => hhBox M) := by ext h; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      rw [e]; exact isCompact_univ_pi fun _ => hhBox_compact M
    · have e : {y : Fin (T + 1) → J → G → ℝ | ∀ t j, y t j ∈ E.Y t j} =
          Set.univ.pi (fun t => Set.univ.pi (fun j => E.Y t j)) := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      rw [e]; exact isCompact_univ_pi fun t => isCompact_univ_pi fun j => E.Y_compact t j
  have hKn : (E.aggBox M).Nonempty :=
    ⟨(fun _ => 0, fun _ _ => 0),
      fun _ => ⟨fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, hM⟩, fun _ _ => ⟨le_rfl, by norm_num⟩⟩,
      fun t j => E.Y_zero t j⟩
  have hΓsub : ∀ z, E.pfΓ M z ⊆ E.aggBox M := fun _ _ hu =>
    ⟨fun i => (hu.1 i).1.1, fun t j => (hu.2 t j).1⟩
  have hΓc : ∀ z, Convex ℝ (E.pfΓ M z) := fun z =>
    Convex.prod (fun _ ha _ hb _ _ hα hβ hαβ i => E.hhDem_convex M i z (ha i) (hb i) hα hβ hαβ)
      (fun _ ha _ hb _ _ hα hβ hαβ t j =>
        supply_convex (E.Y t j) (E.Y_convex t j) _ (ha t j) (hb t j) hα hβ hαβ)
  have hΓn : ∀ z, (E.pfΓ M z).Nonempty := fun z =>
    Set.Nonempty.prod
      ⟨fun i => (E.hhDem_nonempty hM i z).some, fun i => (E.hhDem_nonempty hM i z).some_mem⟩
      ⟨fun t j => (supply_nonempty (E.Y t j) (E.Y_compact t j) ⟨0, E.Y_zero t j⟩ _).some,
        fun t j => (supply_nonempty (E.Y t j) (E.Y_compact t j) ⟨0, E.Y_zero t j⟩ _).some_mem⟩
  obtain ⟨pv, hpv, a, ha, hmax⟩ := joint_gnd (PPF T G J) (PPF_convex T) (PPF_compact T)
    (PPF_nonempty T) (E.aggBox M) hKc hKk hKn E.pfNet E.pfNet_cont (E.pfΓ M) hΓsub hΓc hΓn
    (E.pfΓ_closed hM)
  have hret := retrPPF_fix T pv hpv
  set hh := a.1
  set y := a.2
  have hyY : ∀ t j, y t j ∈ E.Y t j := fun t j => (ha.2 t j).1
  have hposY : ∀ t j, posY (y t j) = y t j := fun t j => posY_eq (E.Y_nonneg t j _ (hyY t j))
  -- Inductive clearing across periods t = 0, 1, ..., T
  have hclear_ind : ∀ n : ℕ, (hn : n ≤ T) →
      (∀ g, E.pfNet a (⟨n, Nat.lt_succ_of_le hn⟩, Sum.inl g) ≤ 0) ∧
      (∀ (hlt : n < T) (j : J), ∑ i, (hh i).2.2 ⟨n, hlt⟩ j ≤ 1) := by
    intro n
    induction n with
    | zero =>
      intro h0
      let t0 : Fin (T + 1) := ⟨0, Nat.lt_succ_of_le h0⟩
      have hwal : vd pv t0 (E.pfNet a) ≤ 0 :=
        E.pf_walras_zero hpv hret hposY fun i => (ha.1 i).1.2 t0
      refine ⟨fun g => ?_, fun hlt j => ?_⟩
      · have h := hmax (bump pv t0 (Sum.inl g)) (bump_PPF_mem hpv t0 (Sum.inl g) (fun _ => ⟨g, rfl⟩))
        rw [bump_sum] at h; linarith
      · have hne : t0 ≠ Fin.last T := fun heq => by
          have := congrArg Fin.val heq; simp [t0] at this; omega
        have h := hmax (bump pv t0 (Sum.inr j)) (bump_PPF_mem hpv t0 (Sum.inr j) (fun h => absurd h hne))
        rw [bump_sum] at h
        have hnet : E.pfNet a (t0, Sum.inr j) ≤ 0 := by linarith
        simp only [pfNet, t0, hlt, ↓reduceDIte] at hnet
        linarith
    | succ m ih =>
      intro hm1
      have hm_lt : m < T := Nat.lt_of_succ_le hm1
      have hprev_θ : ∀ j : J, ∑ i, (hh i).2.2 ⟨m, hm_lt⟩ j ≤ 1 := (ih hm_lt.le).2 hm_lt
      let tm : Fin (T + 1) := ⟨m + 1, Nat.lt_succ_of_le hm1⟩
      have hwal : vd pv tm (E.pfNet a) ≤ 0 :=
        E.pf_walras_succ hpv hret hposY hm1 hprev_θ fun i => (ha.1 i).1.2 tm
      refine ⟨fun g => ?_, fun hlt j => ?_⟩
      · have h := hmax (bump pv tm (Sum.inl g)) (bump_PPF_mem hpv tm (Sum.inl g) (fun _ => ⟨g, rfl⟩))
        rw [bump_sum] at h; linarith
      · have hne : tm ≠ Fin.last T := fun heq => by
          have := congrArg Fin.val heq; simp [tm] at this; omega
        have h := hmax (bump pv tm (Sum.inr j)) (bump_PPF_mem hpv tm (Sum.inr j) (fun h => absurd h hne))
        rw [bump_sum] at h
        have hnet : E.pfNet a (tm, Sum.inr j) ≤ 0 := by linarith
        simp only [pfNet, tm, hlt, ↓reduceDIte] at hnet
        linarith
  refine ⟨pv, hpv, hh, y, fun t j => ⟨hyY t j, fun y' hy' => ?_⟩,
    fun i => ⟨(ha.1 i).1, fun x' hx' => (ha.1 i).2 x' hx'⟩,
    fun t g => ?_, fun t j => (hclear_ind t.val (Nat.le_of_lt t.isLt)).2 t.isLt j⟩
  · have h := (ha.2 t j).2 y' hy'; rwa [hret] at h
  · have hnet := (hclear_ind t.val (Nat.le_of_lt_succ t.isLt)).1 g
    simp only [pfNet] at hnet
    linarith

omit [Nonempty I] in
/-- **Unbounded multi-period perfect-foresight ownership–storage equilibrium existence:**
under semi-strict quasi-concavity of intertemporal preferences `U i`, removing the artificial
consumption/storage/share box bounds yields a full unbounded multi-period perfect-foresight
equilibrium where EVERY household optimises over ALL non-negative multi-period plans `(c', k', θ') ≥ 0`
simultaneously across all dates `0, ..., T` with zero debt and zero forward sales. -/
theorem perfect_foresight_equilibrium_exists
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c')) :
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      -- (1) Enterprises maximise spot operating value at every date
      (∀ t j, y t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      -- (2) Households globally optimise intertemporal utility over ALL unbounded non-negative plans
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧ (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, E.budLHS pv y t (hh i) ≤ E.budRHS i pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, E.budLHS pv y t x' ≤ E.budRHS i pv (hh, y) t) →
          E.U i x'.1 ≤ E.U i (hh i).1)) ∧
      -- (3) Spot goods markets clear at every period (with physical storage carry-in/out)
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      -- (4) Endogenous enterprise share inheritance markets clear at every transition t < T
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) := by
  -- Uniform finite upper bound on total physically producible + storable goods across all dates
  have hYb : ∀ t j, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ E.Y t j, ∀ g, y g ≤ B := fun t j => by
    obtain ⟨R, hR⟩ := (E.Y_compact t j).isBounded.subset_closedBall (0 : G → ℝ)
    refine ⟨max R 0, le_max_right _ _, fun y hy g => ?_⟩
    have h1 : ‖y g‖ ≤ ‖y‖ := norm_le_pi_norm y g
    have h2 : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hy
    exact (le_abs_self (y g)).trans ((Real.norm_eq_abs (y g) ▸ h1).trans (h2.trans (le_max_left _ _)))
  choose BY hBY0 hBY using hYb
  let γMax : ℝ := Finset.univ.sup' Finset.univ_nonempty E.γ
  have hγMax : 0 ≤ γMax := (E.γ_nonneg (Classical.arbitrary G)).trans
    (Finset.le_sup' E.γ (Finset.mem_univ _))
  let stepCap : ℕ → ℝ := fun n =>
    if h : n < T + 1 then
      (∑ i, ∑ g, E.ω i ⟨n, h⟩ g) + ∑ j, BY ⟨n, h⟩ j
    else 0
  have hstepCap_nn : ∀ n, 0 ≤ stepCap n := fun n => by
    unfold stepCap
    split_ifs
    · exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => (E.ω_pos i _ g).le)
        (Finset.sum_nonneg fun j _ => hBY0 _ j)
    · exact le_rfl
  let avail : ℕ → ℝ := Nat.rec (stepCap 0) (fun m acc => stepCap (m + 1) + γMax * acc)
  have havail_nn : ∀ n, 0 ≤ avail n := fun n => by
    induction n with
    | zero => exact hstepCap_nn 0
    | succ m ih => exact add_nonneg (hstepCap_nn (m + 1)) (mul_nonneg hγMax ih)
  have hRngNe : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  let M : ℝ := (Finset.range (T + 1)).sup' hRngNe avail + 1
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ avail 0 := havail_nn 0
    have hle : avail 0 ≤ (Finset.range (T + 1)).sup' hRngNe avail :=
      Finset.le_sup' avail (Finset.mem_range.mpr (Nat.zero_lt_succ T))
    linarith
  obtain ⟨pv, hpv, hh, y, hyOpt, hhhOpt, hclearG, hclearθ⟩ := E.pf_bounded hM0
  -- Prove every household's equilibrium consumption and storage are strictly below M
  have hsum_bound : ∀ n : ℕ, (hn : n ≤ T) →
      ∀ g, (∑ i, (hh i).1 ⟨n, Nat.lt_succ_of_le hn⟩ g) +
        (∑ i, kOut (hh i).2.1 ⟨n, Nat.lt_succ_of_le hn⟩ g) ≤ avail n := by
    intro n
    induction n with
    | zero =>
      intro h0 g
      have hcg := hclearG ⟨0, Nat.lt_succ_of_le h0⟩ g
      have hk0 : ∑ i, E.kIn (hh i).2.1 ⟨0, Nat.lt_succ_of_le h0⟩ g = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [kIn]
      have hωle : ∑ i, E.ω i ⟨0, Nat.lt_succ_of_le h0⟩ g ≤
          ∑ i, ∑ g', E.ω i ⟨0, Nat.lt_succ_of_le h0⟩ g' :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun g' _ => (E.ω_pos i _ g').le) (Finset.mem_univ g)
      have hyle : ∑ j, y ⟨0, Nat.lt_succ_of_le h0⟩ j g ≤ ∑ j, BY ⟨0, Nat.lt_succ_of_le h0⟩ j :=
        Finset.sum_le_sum fun j _ => hBY _ j _ (hyOpt _ j).1 g
      have hav0 : avail 0 = (∑ i, ∑ g', E.ω i ⟨0, Nat.lt_succ_of_le h0⟩ g') +
          ∑ j, BY ⟨0, Nat.lt_succ_of_le h0⟩ j := by
        simp [avail, stepCap]
      linarith
    | succ m ih =>
      intro hm1 g
      have hm_lt : m < T := Nat.lt_of_succ_le hm1
      have hprev := ih hm_lt.le g
      have hcg := hclearG ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g
      have hkin : ∑ i, E.kIn (hh i).2.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g ≤ γMax * avail m := by
        have h1 : ∑ i, E.kIn (hh i).2.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g =
            E.γ g * ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [kIn]
        have hk_le : ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g ≤ avail m := by
          have hc_nn : 0 ≤ ∑ i, (hh i).1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩ g :=
            Finset.sum_nonneg fun i _ => ((hhhOpt i).1.1.1 _ g).1
          have heq_out : ∑ i, kOut (hh i).2.1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩ g =
              ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g :=
            Finset.sum_congr rfl fun i _ => by simp [kOut, hm_lt]
          linarith
        have hγle : E.γ g ≤ γMax := Finset.le_sup' E.γ (Finset.mem_univ g)
        have hk_nn : 0 ≤ ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g :=
          Finset.sum_nonneg fun i _ => ((hhhOpt i).1.1.2.1 _ g).1
        rw [h1]
        exact (mul_le_mul_of_nonneg_right hγle hk_nn).trans (mul_le_mul_of_nonneg_left hk_le hγMax)
      have hωle : ∑ i, E.ω i ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g ≤
          ∑ i, ∑ g', E.ω i ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g' :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun g' _ => (E.ω_pos i _ g').le) (Finset.mem_univ g)
      have hyle : ∑ j, y ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j g ≤
          ∑ j, BY ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j :=
        Finset.sum_le_sum fun j _ => hBY _ j _ (hyOpt _ j).1 g
      have havm : avail (m + 1) =
          (∑ i, ∑ g', E.ω i ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g') +
          (∑ j, BY ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j) + γMax * avail m := by
        simp [avail, stepCap, hm_lt]
      linarith
  have hc_lt : ∀ i t g, (hh i).1 t g < M := fun i t g => by
    have h1 : (hh i).1 t g ≤ ∑ i', (hh i').1 t g :=
      Finset.single_le_sum (fun i' _ => ((hhhOpt i').1.1.1 t g).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i', kOut (hh i').2.1 t g := Finset.sum_nonneg fun i' _ => by
      unfold kOut
      split_ifs
      · exact ((hhhOpt i').1.1.2.1 _ g).1
      · exact le_rfl
    have h3 := hsum_bound t.val (Nat.le_of_lt_succ t.isLt) g
    have h4 : avail t.val ≤ (Finset.range (T + 1)).sup' hRngNe avail :=
      Finset.le_sup' avail (Finset.mem_range.mpr t.isLt)
    linarith
  have hk_lt : ∀ i (t : Fin T) g, (hh i).2.1 t g < M := fun i t g => by
    have h1 : (hh i).2.1 t g ≤ ∑ i', kOut (hh i').2.1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g := by
      have heq : ∑ i', kOut (hh i').2.1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g =
          ∑ i', (hh i').2.1 t g :=
        Finset.sum_congr rfl fun i' _ => by simp [kOut, t.isLt]
      rw [heq]
      exact Finset.single_le_sum (fun i' _ => ((hhhOpt i').1.1.2.1 t g).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i', (hh i').1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g :=
      Finset.sum_nonneg fun i' _ => ((hhhOpt i').1.1.1 _ g).1
    have h3 := hsum_bound t.val (Nat.le_of_lt t.isLt) g
    have h4 : avail t.val ≤ (Finset.range (T + 1)).sup' hRngNe avail :=
      Finset.le_sup' avail (Finset.mem_range.mpr (Nat.lt_succ_of_lt t.isLt))
    linarith
  have hθ_lt : ∀ i (t : Fin T) j, (hh i).2.2 t j < 2 := fun i t j => by
    have h1 : (hh i).2.2 t j ≤ ∑ i', (hh i').2.2 t j :=
      Finset.single_le_sum (fun i' _ => ((hhhOpt i').1.1.2.2 t j).1) (Finset.mem_univ i)
    linarith [hclearθ t j]
  refine ⟨pv, hpv, hh, y, hyOpt, fun i => ⟨fun t g => ((hhhOpt i).1.1.1 t g).1,
    fun t g => ((hhhOpt i).1.1.2.1 t g).1, fun t j => ((hhhOpt i).1.1.2.2 t j).1,
    (hhhOpt i).1.2, fun x' hx1 hx2 hx3 hxbud => ?_⟩, hclearG, hclearθ⟩
  by_contra hlt
  push Not at hlt
  -- Pull x' toward hh i along a small step α ∈ (0, 1) so the blend lies strictly inside hhBox M
  let maxX : ℝ :=
    (Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (T + 1) × G => x'.1 p.1 p.2)) +
    (if hT : 0 < T then
      have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × G => x'.2.1 p.1 p.2) +
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × J => x'.2.2 p.1 p.2)
    else 0) + 1
  have hmaxX_pos : 0 < maxX := by
    have h1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (T + 1) × G => x'.1 p.1 p.2) :=
      (hx1 0 (Classical.arbitrary G)).trans
        (Finset.le_sup' (fun p : Fin (T + 1) × G => x'.1 p.1 p.2)
          (Finset.mem_univ ((0 : Fin (T + 1)), Classical.arbitrary G)))
    have h2 : 0 ≤ (if hT : 0 < T then
        have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × G => x'.2.1 p.1 p.2) +
        Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × J => x'.2.2 p.1 p.2)
      else 0) := by
      split_ifs with hT
      · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
        exact add_nonneg
          ((hx2 ⟨0, hT⟩ (Classical.arbitrary G)).trans
            (Finset.le_sup' (fun p : Fin T × G => x'.2.1 p.1 p.2)
              (Finset.mem_univ ((⟨0, hT⟩ : Fin T), Classical.arbitrary G))))
          ((hx3 ⟨0, hT⟩ (Classical.arbitrary J)).trans
            (Finset.le_sup' (fun p : Fin T × J => x'.2.2 p.1 p.2)
              (Finset.mem_univ ((⟨0, hT⟩ : Fin T), Classical.arbitrary J))))
      · exact le_rfl
    linarith
  let gapC : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (T + 1) × G => M - (hh i).1 p.1 p.2)
  have hgapC : 0 < gapC := by
    rw [Finset.lt_inf'_iff]; intro p _; linarith [hc_lt i p.1 p.2]
  let gapKT : ℝ :=
    if hT : 0 < T then
      have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      min (Finset.univ.inf' Finset.univ_nonempty (fun p : Fin T × G => M - (hh i).2.1 p.1 p.2))
          (Finset.univ.inf' Finset.univ_nonempty (fun p : Fin T × J => 2 - (hh i).2.2 p.1 p.2))
    else 1
  have hgapKT : 0 < gapKT := by
    simp only [gapKT]
    split_ifs with hT
    · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      exact lt_min
        ((Finset.lt_inf'_iff _).mpr fun p _ => by linarith [hk_lt i p.1 p.2])
        ((Finset.lt_inf'_iff _).mpr fun p _ => by linarith [hθ_lt i p.1 p.2])
    · exact one_pos
  let gap : ℝ := min gapC gapKT
  have hgap : 0 < gap := lt_min hgapC hgapKT
  let α : ℝ := min (1 / 2) (gap / maxX)
  have hα0 : 0 < α := lt_min (by norm_num) (div_pos hgap hmaxX_pos)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hαM : α * maxX ≤ gap := by
    have h1 := min_le_right (1 / 2 : ℝ) (gap / maxX)
    exact (mul_le_mul_of_nonneg_right h1 hmaxX_pos.le).trans_eq (div_mul_cancel₀ gap hmaxX_pos.ne')
  let xBlend : HHPlan T G J := (1 - α) • hh i + α • x'
  have hxB_box : xBlend ∈ hhBox (T := T) (G := G) (J := J) M := by
    refine ⟨fun t g => ⟨?_, ?_⟩, fun t g => ⟨?_, ?_⟩, fun t j => ⟨?_, ?_⟩⟩ <;>
      simp only [xBlend, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · exact add_nonneg (mul_nonneg (by linarith) ((hhhOpt i).1.1.1 t g).1)
        (mul_nonneg hα0.le (hx1 t g))
    · have hxle : x'.1 t g ≤ maxX := by
        have h1 : x'.1 t g ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun p : Fin (T + 1) × G => x'.1 p.1 p.2) :=
          Finset.le_sup' (fun p : Fin (T + 1) × G => x'.1 p.1 p.2) (Finset.mem_univ (t, g))
        have h2 : 0 ≤ (if hT : 0 < T then
            have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
            Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × G => x'.2.1 p.1 p.2) +
            Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × J => x'.2.2 p.1 p.2)
          else 0) := by
          split_ifs with hT
          · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
            exact add_nonneg
              ((hx2 ⟨0, hT⟩ (Classical.arbitrary G)).trans
                (Finset.le_sup' (fun p : Fin T × G => x'.2.1 p.1 p.2)
                  (Finset.mem_univ ((⟨0, hT⟩ : Fin T), Classical.arbitrary G))))
              ((hx3 ⟨0, hT⟩ (Classical.arbitrary J)).trans
                (Finset.le_sup' (fun p : Fin T × J => x'.2.2 p.1 p.2)
                  (Finset.mem_univ ((⟨0, hT⟩ : Fin T), Classical.arbitrary J))))
          · exact le_rfl
        linarith
      have hgle : gap ≤ M - (hh i).1 t g :=
        (min_le_left _ _).trans (Finset.inf'_le (fun p : Fin (T + 1) × G => M - (hh i).1 p.1 p.2)
          (Finset.mem_univ (t, g)))
      have h1 : α * x'.1 t g ≤ gap := (mul_le_mul_of_nonneg_left hxle hα0.le).trans hαM
      have h2 : (1 - α) * (hh i).1 t g ≤ (hh i).1 t g :=
        mul_le_of_le_one_left ((hhhOpt i).1.1.1 t g).1 (by linarith)
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) ((hhhOpt i).1.1.2.1 t g).1)
        (mul_nonneg hα0.le (hx2 t g))
    · have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t.val) t.isLt
      have : Nonempty (Fin T) := ⟨t⟩
      have hxle : x'.2.1 t g ≤ maxX := by
        have h1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (T + 1) × G => x'.1 p.1 p.2) :=
          (hx1 0 (Classical.arbitrary G)).trans
            (Finset.le_sup' (fun p : Fin (T + 1) × G => x'.1 p.1 p.2)
              (Finset.mem_univ ((0 : Fin (T + 1)), Classical.arbitrary G)))
        have h2 : x'.2.1 t g ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × G => x'.2.1 p.1 p.2) :=
          Finset.le_sup' (fun p : Fin T × G => x'.2.1 p.1 p.2) (Finset.mem_univ (t, g))
        have h3 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × J => x'.2.2 p.1 p.2) :=
          (hx3 t (Classical.arbitrary J)).trans
            (Finset.le_sup' (fun p : Fin T × J => x'.2.2 p.1 p.2)
              (Finset.mem_univ (t, Classical.arbitrary J)))
        simp only [maxX, hT, ↓reduceDIte]
        linarith
      have hgle : gap ≤ M - (hh i).2.1 t g := by
        refine (min_le_right _ _).trans ?_
        simp only [gapKT, hT, ↓reduceDIte]
        exact (min_le_left _ _).trans
          (Finset.inf'_le (fun p : Fin T × G => M - (hh i).2.1 p.1 p.2) (Finset.mem_univ (t, g)))
      have h1 : α * x'.2.1 t g ≤ gap := (mul_le_mul_of_nonneg_left hxle hα0.le).trans hαM
      have h2 : (1 - α) * (hh i).2.1 t g ≤ (hh i).2.1 t g :=
        mul_le_of_le_one_left ((hhhOpt i).1.1.2.1 t g).1 (by linarith)
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) ((hhhOpt i).1.1.2.2 t j).1)
        (mul_nonneg hα0.le (hx3 t j))
    · have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t.val) t.isLt
      have : Nonempty (Fin T) := ⟨t⟩
      have hxle : x'.2.2 t j ≤ maxX := by
        have h1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (T + 1) × G => x'.1 p.1 p.2) :=
          (hx1 0 (Classical.arbitrary G)).trans
            (Finset.le_sup' (fun p : Fin (T + 1) × G => x'.1 p.1 p.2)
              (Finset.mem_univ ((0 : Fin (T + 1)), Classical.arbitrary G)))
        have h2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × G => x'.2.1 p.1 p.2) :=
          (hx2 t (Classical.arbitrary G)).trans
            (Finset.le_sup' (fun p : Fin T × G => x'.2.1 p.1 p.2)
              (Finset.mem_univ (t, Classical.arbitrary G)))
        have h3 : x'.2.2 t j ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin T × J => x'.2.2 p.1 p.2) :=
          Finset.le_sup' (fun p : Fin T × J => x'.2.2 p.1 p.2) (Finset.mem_univ (t, j))
        simp only [maxX, hT, ↓reduceDIte]
        linarith
      have hgle : gap ≤ 2 - (hh i).2.2 t j := by
        refine (min_le_right _ _).trans ?_
        simp only [gapKT, hT, ↓reduceDIte]
        exact (min_le_right _ _).trans
          (Finset.inf'_le (fun p : Fin T × J => 2 - (hh i).2.2 p.1 p.2) (Finset.mem_univ (t, j)))
      have h1 : α * x'.2.2 t j ≤ gap := (mul_le_mul_of_nonneg_left hxle hα0.le).trans hαM
      have h2 : (1 - α) * (hh i).2.2 t j ≤ (hh i).2.2 t j :=
        mul_le_of_le_one_left ((hhhOpt i).1.1.2.2 t j).1 (by linarith)
      linarith
  have hxB_bud : xBlend ∈ E.hhBud M i (pv, (hh, y)) := by
    refine ⟨hxB_box, fun t => ?_⟩
    rw [E.budLHS_lin]
    have h1 := mul_le_mul_of_nonneg_left ((hhhOpt i).1.2 t) (by linarith : (0 : ℝ) ≤ 1 - α)
    have h2 := mul_le_mul_of_nonneg_left (hxbud t) hα0.le
    linarith
  have hle_opt := (hhhOpt i).2 xBlend hxB_bud
  simp only [xBlend, Prod.fst_add, Prod.smul_fst] at hle_opt
  have hlt_ss := hss i (hh i).1 x'.1 hlt α hα0 hα1
  linarith

end PFHorizonEconomy

end FiniteHorizonExistence

/-! ### Part 2: Intertemporal Euler equations and no-bubble fundamental equity pricing -/

section IntertemporalEulerAndValuation

/-- **Intertemporal physical storage Euler inequality and equality:**
for a household maximising `u_t(c_t) + β * u_{t+1}(c_{t+1})` with concave differentiable period
utilities (`u_t, u_{t+1}`), spot prices `p_t, p_{t+1} > 0`, and physical storage carry-over
`γ ≥ 0`, shifting `ε` units of storage `(k_t + ε)` financed by `c_t - ε` and consuming
`c_{t+1} + γ * ε` yields the exact storage Euler inequality `β * γ * u'_{t+1}(c_{t+1}) ≤ u'_t(c_t)`
(in own-good terms), with **exact equality** whenever storage is strictly positive `0 < k_t`. -/
theorem perfect_foresight_storage_euler {u₀ u₁ : ℝ → ℝ} {u₀' u₁' : ℝ}
    {β γ c₀ c₁ k : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hk : 0 ≤ k)
    (hd₀ : HasDerivAt u₀ u₀' c₀) (hd₁ : HasDerivAt u₁ u₁' c₁)
    (hopt : ∀ ε : ℝ, -k ≤ ε → ε < c₀ → 0 < c₁ + γ * ε →
      u₀ (c₀ - ε) + β * u₁ (c₁ + γ * ε) ≤ u₀ c₀ + β * u₁ c₁) :
    β * γ * u₁' ≤ u₀' ∧ (0 < k → β * γ * u₁' = u₀') := by
  let f : ℝ → ℝ := fun ε => u₀ (c₀ - ε) + β * u₁ (c₁ + γ * ε)
  have hf_deriv : HasDerivAt f (-u₀' + β * γ * u₁') 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => c₀ - ε) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub c₀
    have h2 : HasDerivAt (fun ε : ℝ => c₁ + γ * ε) γ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul γ).const_add c₁
    have h3 : HasDerivAt (fun ε => u₀ (c₀ - ε)) (u₀' * (-1)) 0 := by
      have hd0' : HasDerivAt u₀ u₀' (c₀ - 0) := by simpa using hd₀
      exact hd0'.comp 0 h1
    have h4 : HasDerivAt (fun ε => β * u₁ (c₁ + γ * ε)) (β * (u₁' * γ)) 0 := by
      have hd1' : HasDerivAt u₁ u₁' (c₁ + γ * 0) := by simpa using hd₁
      exact (hd1'.comp 0 h2).const_mul β
    convert h3.add h4 using 1
    ring
  have hf_le_right : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ f 0 := by
    have hδ : 0 < min c₀ (if 0 < |γ| then c₁ / (2 * |γ|) else 1) := by
      refine lt_min hc₀ ?_
      split_ifs with hγ
      · exact div_pos hc₁ (by positivity)
      · exact one_pos
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have h1 : -k ≤ ε := by linarith [hε.1]
    have h2 : ε < c₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have h3 : 0 < c₁ + γ * ε := by
      by_cases hγ : 0 < |γ|
      · have hεb : ε < c₁ / (2 * |γ|) := by
          have := lt_of_lt_of_le hε.2 (min_le_right _ _)
          simpa [hγ] using this
        have hmul : |γ| * ε < c₁ / 2 := by
          have h := (lt_div_iff₀ (by positivity : 0 < 2 * |γ|)).mp hεb
          linarith
        have habs : -(γ * ε) ≤ |γ| * ε := by
          have := neg_abs_le γ
          nlinarith [hε.1]
        linarith
      · have hγ0 : γ = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hγ) (abs_nonneg γ))
        simp [hγ0, hc₁]
    simpa [f] using hopt ε h1 h2 h3
  have hle : -u₀' + β * γ * u₁' ≤ 0 := by
    have hslope := hf_deriv.tendsto_slope_zero_right
    have hnonpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ * (f ε - f 0) ≤ 0 := by
      filter_upwards [hf_le_right, self_mem_nhdsWithin] with ε hε hpos
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonpos.mpr hε)
    exact le_of_tendsto (by simpa [smul_eq_mul] using hslope) hnonpos
  refine ⟨by linarith, fun hk_pos => ?_⟩
  have hf_le_left : ∀ᶠ ε in 𝓝[<] (0 : ℝ), f ε ≤ f 0 := by
    have hδ : 0 < min k (if 0 < |γ| then c₁ / (2 * |γ|) else 1) := by
      refine lt_min hk_pos ?_
      split_ifs with hγ
      · exact div_pos hc₁ (by positivity)
      · exact one_pos
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with ε hε
    have h1 : -k ≤ ε := by linarith [hε.1, min_le_left k (if 0 < |γ| then c₁ / (2 * |γ|) else 1)]
    have h2 : ε < c₀ := lt_trans hε.2 hc₀
    have h3 : 0 < c₁ + γ * ε := by
      by_cases hγ : 0 < |γ|
      · have hεb : -ε < c₁ / (2 * |γ|) := by
          have := lt_of_le_of_lt (neg_le_neg (min_le_right k (if 0 < |γ| then c₁ / (2 * |γ|) else 1))) hε.1
          simp only [hγ, ite_true] at this
          linarith
        have hmul : |γ| * (-ε) < c₁ / 2 := by
          have h := (lt_div_iff₀ (by positivity : 0 < 2 * |γ|)).mp hεb
          linarith
        have habs : -(γ * ε) ≤ |γ| * (-ε) := by
          have := le_abs_self γ
          nlinarith [hε.2]
        linarith
      · have hγ0 : γ = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hγ) (abs_nonneg γ))
        simp [hγ0, hc₁]
    simpa [f] using hopt ε h1 h2 h3
  have hge : 0 ≤ -u₀' + β * γ * u₁' := by
    have hslope := hf_deriv.tendsto_slope_zero_left
    have hnonneg : ∀ᶠ ε in 𝓝[<] (0 : ℝ), 0 ≤ ε⁻¹ * (f ε - f 0) := by
      filter_upwards [hf_le_left, self_mem_nhdsWithin] with ε hε hneg
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt hneg)) (sub_nonpos.mpr hε)
    exact ge_of_tendsto (by simpa [smul_eq_mul] using hslope) hnonneg
  linarith

/-- **Intertemporal ownership-inheritance Euler equation:**
buying `ε` additional enterprise shares at price `v₀ > 0` (reducing period-`0` consumption by
`v₀ * ε / p₀`) and receiving period-`1` effective payout `μ * (d₁ + v₁) * ε / p₁` yields
`β * μ * (u₁' / p₁) * (d₁ + v₁) ≤ (u₀' / p₀) * v₀`, with **exact equality** whenever `0 < θ`. -/
theorem perfect_foresight_equity_euler {u₀ u₁ : ℝ → ℝ} {u₀' u₁' : ℝ}
    {β μ p₀ p₁ v₀ d₁ v₁ c₀ c₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hv₀ : 0 < v₀)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hθ : 0 ≤ θ)
    (hd₀ : HasDerivAt u₀ u₀' c₀) (hd₁ : HasDerivAt u₁ u₁' c₁)
    (hopt : ∀ ε : ℝ, -θ ≤ ε → v₀ * ε / p₀ < c₀ → 0 < c₁ + μ * (d₁ + v₁) * ε / p₁ →
      u₀ (c₀ - v₀ * ε / p₀) + β * u₁ (c₁ + μ * (d₁ + v₁) * ε / p₁) ≤ u₀ c₀ + β * u₁ c₁) :
    β * μ * (u₁' / p₁) * (d₁ + v₁) ≤ (u₀' / p₀) * v₀ ∧
    (0 < θ → β * μ * (u₁' / p₁) * (d₁ + v₁) = (u₀' / p₀) * v₀) := by
  have hsc : 0 < v₀ / p₀ := div_pos hv₀ hp₀
  have h1 := perfect_foresight_storage_euler (u₀ := u₀) (u₁ := u₁) (u₀' := u₀') (u₁' := u₁')
    (β := β) (γ := μ * (d₁ + v₁) / p₁ / (v₀ / p₀)) (c₀ := c₀) (c₁ := c₁)
    (k := θ * (v₀ / p₀)) hc₀ hc₁ (mul_nonneg hθ hsc.le) hd₀ hd₁ (fun δ hδ1 hδ2 hδ3 => by
      have hε : -θ ≤ δ / (v₀ / p₀) := by
        rw [le_div_iff₀ hsc]; linarith
      have hε2 : v₀ * (δ / (v₀ / p₀)) / p₀ = δ := by field_simp [hp₀.ne', hv₀.ne']
      have hε3 : μ * (d₁ + v₁) * (δ / (v₀ / p₀)) / p₁ =
          (μ * (d₁ + v₁) / p₁ / (v₀ / p₀)) * δ := by field_simp [hp₀.ne', hp₁.ne', hv₀.ne']
      have h := hopt (δ / (v₀ / p₀)) hε (by rwa [hε2]) (by rwa [hε3])
      rwa [hε2, hε3] at h)
  constructor
  · have h := mul_le_mul_of_nonneg_right h1.1 hsc.le
    have hL : β * (μ * (d₁ + v₁) / p₁ / (v₀ / p₀)) * u₁' * (v₀ / p₀) =
        β * μ * (u₁' / p₁) * (d₁ + v₁) := by field_simp [hp₀.ne', hp₁.ne', hv₀.ne']
    have hR : u₀' * (v₀ / p₀) = (u₀' / p₀) * v₀ := by ring
    linarith
  · intro hθp
    have h := congrArg (· * (v₀ / p₀)) (h1.2 (mul_pos hθp hsc))
    have hL : β * (μ * (d₁ + v₁) / p₁ / (v₀ / p₀)) * u₁' * (v₀ / p₀) =
        β * μ * (u₁' / p₁) * (d₁ + v₁) := by field_simp [hp₀.ne', hp₁.ne', hv₀.ne']
    have hR : u₀' * (v₀ / p₀) = (u₀' / p₀) * v₀ := by ring
    linarith

/-- **Recursive backward no-bubble fundamental equity valuation:**
given positive intertemporal marginal valuations `m : Fin (T + 1) → ℝ` (`m t = β^t * u'_t / p_t`),
enterprise dividends `d : Fin (T + 1) → ℝ`, share prices `v : Fin (T + 1) → ℝ` satisfying the
terminal no-bubble condition `v (Fin.last T) = 0` and the one-step ownership Euler recursion
`m t * v t = μ * m (t + 1) * (d (t + 1) + v (t + 1))` for all `t < T`, every period's share price
equals the exact discounted present value of future enterprise dividends (zero bubbles, zero debt):
`m t * v t = ∑ τ ∈ Finset.Ioc t (Fin.last T), μ ^ (τ.val - t.val) * m τ * d τ`. -/
theorem backward_fundamental_equity_value {T : ℕ} {μ : ℝ}
    {m d v : Fin (T + 1) → ℝ}
    (hvT : v (Fin.last T) = 0)
    (heuler : ∀ t : Fin T,
      m t.castSucc * v t.castSucc = μ * m t.succ * (d t.succ + v t.succ)) :
    ∀ t : Fin (T + 1),
      m t * v t = ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) => t.val < τ.val),
        μ ^ (τ.val - t.val) * m τ * d τ := by
  intro t
  have hmain : ∀ k : ℕ, (hk : k ≤ T) →
      let s : Fin (T + 1) := ⟨T - k, by omega⟩
      m s * v s = ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) => s.val < τ.val),
        μ ^ (τ.val - s.val) * m τ * d τ := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only
      have hs : (⟨T - 0, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simp)
      have hlhs : m ⟨T - 0, by omega⟩ * v ⟨T - 0, by omega⟩ = 0 := by rw [hs, hvT, mul_zero]
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hlt := (Finset.mem_filter.mp hτ).2
      have hle := τ.isLt
      omega
    | succ k ih =>
      intro hk1
      have hk : k ≤ T := Nat.le_of_succ_le hk1
      let t0 : Fin T := ⟨T - (k + 1), by omega⟩
      have hcast : t0.castSucc = ⟨T - (k + 1), by omega⟩ := Fin.ext rfl
      have hsucc : t0.succ = ⟨T - k, by omega⟩ := Fin.ext (by simp [t0]; omega)
      have hrec := heuler t0
      rw [hcast, hsucc] at hrec
      have hih := ih hk
      dsimp only at hih ⊢
      rw [hrec, mul_add, mul_assoc μ (m ⟨T - k, by omega⟩) (v ⟨T - k, by omega⟩), hih,
        Finset.mul_sum]
      set S_next := Finset.univ.filter (fun τ : Fin (T + 1) => T - k < τ.val)
      set S_cur := Finset.univ.filter (fun τ : Fin (T + 1) => T - (k + 1) < τ.val)
      have hpart : S_cur = insert (⟨T - k, by omega⟩ : Fin (T + 1)) S_next := by
        ext τ
        simp only [S_cur, S_next, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : τ.val = T - k
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · dsimp; omega
          · omega
      have hnot : (⟨T - k, by omega⟩ : Fin (T + 1)) ∉ S_next := by
        simp [S_next]
      rw [hpart, Finset.sum_insert hnot]
      congr 1
      · have hsub : T - k - (T - (k + 1)) = 1 := by omega
        rw [hsub, pow_one]
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        have hlt : T - k < τ.val := (Finset.mem_filter.mp hτ).2
        have hexp : τ.val - (T - (k + 1)) = (τ.val - (T - k)) + 1 := by omega
        rw [hexp, pow_succ']
        ring
  have heq : t = ⟨T - (T - t.val), by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  exact hmain (T - t.val) (Nat.sub_le T t.val)

end IntertemporalEulerAndValuation

/-! ### Part 3: Infinite-horizon stationary perfect-foresight equilibrium -/

section InfiniteHorizonStationary

/-- **Infinite-horizon stationary perfect-foresight ownership–storage equilibrium:**
consider an infinite-horizon (`ℕ`) economy with discount factor `β ∈ (0, 1)`, log period utility,
non-storable-or-depreciating physical storage `0 ≤ γ` with `β * γ ≤ 1`, tradable equity float
`μ ∈ (0, 1]`, household endowments `ω_i > 0`, founding shares `θ₀ i > 0` (`∑ i, θ₀ i = 1`), and
constant productive enterprise dividend `D > 0` per period.

At the unique stationary share price **`v* = (β * μ / (1 - β * μ)) * D`**:
1. every household's stationary plan `c*_i = ω_i + θ₀ i * D`, `k*_i = 0`, `θ*_i = θ₀ i` clears all
   spot goods and ownership share markets at every period `t ∈ ℕ`;
2. **global infinite-horizon optimality from non-negative equity and storage alone (no debt, no
   shorting, no extra transversality condition needed):** for EVERY feasible infinite-horizon plan
   `(c_t, k_t, θ_t)_{t ∈ ℕ}` (`c_t > 0`, `k_t ≥ 0`, `θ_t ≥ 0`) satisfying the period-by-period
   ownership–storage budgets:
   - at every finite truncation `N`, the excess discounted log-utility satisfies the exact telescoping
     bound `∑_{t=0}^N β^t (log(c t) - log(c*_i)) ≤ (β^N / c*_i) * (θ₀ i * v* - k N - v* * θ N)
       ≤ (β^N / c*_i) * (θ₀ i * v*)`;
   - therefore, for ANY limit `L` of the discounted utility difference as `N → ∞`, `L ≤ 0` — no
     feasible debt-free infinite-horizon path can beat the stationary equilibrium! -/
theorem infinite_horizon_stationary_perfect_foresight
    {I : Type*} [Fintype I]
    {β γ μ D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (_hγ0 : 0 ≤ γ) (hβγ : β * γ ≤ 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hD : 0 < D)
    {ω θ₀ : I → ℝ} (hω : ∀ i, 0 < ω i) (hθ0 : ∀ i, 0 < θ₀ i) (hθsum : ∑ i, θ₀ i = 1) :
    let vStar : ℝ := (β * μ / (1 - β * μ)) * D
    let cStar : I → ℝ := fun i => ω i + θ₀ i * D
    0 < vStar ∧
    -- (1) Stationary goods & ownership clearing at every period t ∈ ℕ
    (∑ i, cStar i = (∑ i, ω i) + D) ∧
    (∑ i, θ₀ i = 1) ∧
    -- (2) Exact stationary ownership Euler equation
    (vStar = β * μ * (D + vStar)) ∧
    -- (3) Global infinite-horizon dominance over every debt-free feasible path
    (∀ i (c k θ : ℕ → ℝ),
      (∀ t, 0 < c t) → (∀ t, 0 ≤ k t) → (∀ t, 0 ≤ θ t) →
      (c 0 + k 0 + vStar * θ 0 ≤ ω i + θ₀ i * (D + vStar)) →
      (∀ t, c (t + 1) + k (t + 1) + vStar * θ (t + 1) ≤
        ω i + γ * k t + ((1 - μ) * θ₀ i + μ * θ t) * (D + vStar)) →
      (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (c t) - Real.log (cStar i)) ≤
        (β ^ N / cStar i) * (θ₀ i * vStar - k N - vStar * θ N)) ∧
      (∀ L : ℝ,
        Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (c t) - Real.log (cStar i)))
          atTop (𝓝 L) → L ≤ 0)) := by
  intro vStar cStar
  have hβμ1 : 0 < 1 - β * μ := by nlinarith
  have hvStar_pos : 0 < vStar := mul_pos (div_pos (mul_pos hβ0 hμ0) hβμ1) hD
  have heuler : vStar = β * μ * (D + vStar) := by
    simp only [vStar]
    field_simp [hβμ1.ne']
    ring
  have hclearC : ∑ i, cStar i = (∑ i, ω i) + D := by
    simp only [cStar, Finset.sum_add_distrib, ← Finset.sum_mul, hθsum, one_mul]
  refine ⟨hvStar_pos, hclearC, hθsum, heuler, fun i c k θ hc hk hθ hbud0 hbudS => ?_⟩
  have hcStar_pos : 0 < cStar i := add_pos (hω i) (mul_pos (hθ0 i) hD)
  have hlog : ∀ t, β ^ t * (Real.log (c t) - Real.log (cStar i)) ≤
      (1 / cStar i) * (β ^ t * (c t - cStar i)) := fun t => by
    have h1 : Real.log (c t) - Real.log (cStar i) ≤ (c t - cStar i) / cStar i := by
      rw [← Real.log_div (hc t).ne' hcStar_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos (hc t) hcStar_pos)
      have h3 : c t / cStar i - 1 = (c t - cStar i) / cStar i := by
        rw [sub_div, div_self hcStar_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ0.le t)
    have hrhs : β ^ t * ((c t - cStar i) / cStar i) = (1 / cStar i) * (β ^ t * (c t - cStar i)) := by
      ring
    linarith
  have htele : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (c t - cStar i) ≤
      β ^ N * (θ₀ i * vStar - k N - vStar * θ N) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, cStar]
      linarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep_raw : c (n + 1) - cStar i ≤
          γ * k n + (1 - μ) * θ₀ i * (D + vStar) - θ₀ i * D + μ * θ n * (D + vStar) -
            k (n + 1) - vStar * θ (n + 1) := by
        have := hbudS n
        simp only [cStar]
        linarith
      have hstep := mul_le_mul_of_nonneg_left hstep_raw (pow_nonneg hβ0.le (n + 1))
      have hβn : 0 ≤ β ^ n := pow_nonneg hβ0.le n
      have hγ_le : β ^ (n + 1) * (γ * k n) ≤ β ^ n * k n := by
        have e : β ^ (n + 1) * (γ * k n) = β ^ n * (β * γ) * k n := by rw [pow_succ]; ring
        rw [e]
        have h1 : β ^ n * (β * γ) ≤ β ^ n * 1 := mul_le_mul_of_nonneg_left hβγ hβn
        nlinarith [hk n]
      have hθ_eq : β ^ (n + 1) * (μ * θ n * (D + vStar)) = β ^ n * (vStar * θ n) := by
        rw [pow_succ]
        have : β ^ n * β * (μ * θ n * (D + vStar)) = β ^ n * (β * μ * (D + vStar)) * θ n := by ring
        rw [this, ← heuler]
        ring
      have hconst_eq : β ^ (n + 1) * ((1 - μ) * θ₀ i * (D + vStar) - θ₀ i * D) =
          β ^ (n + 1) * (θ₀ i * vStar) - β ^ n * (θ₀ i * vStar) := by
        rw [pow_succ]
        have : β ^ n * β * ((1 - μ) * θ₀ i * (D + vStar) - θ₀ i * D) =
            β ^ n * θ₀ i * (β * vStar - β * μ * (D + vStar)) := by ring
        rw [this, ← heuler]
        ring
      have hrhs_split : β ^ (n + 1) * (γ * k n + (1 - μ) * θ₀ i * (D + vStar) - θ₀ i * D +
            μ * θ n * (D + vStar) - k (n + 1) - vStar * θ (n + 1)) =
          β ^ (n + 1) * (γ * k n) +
          β ^ (n + 1) * ((1 - μ) * θ₀ i * (D + vStar) - θ₀ i * D) +
          β ^ (n + 1) * (μ * θ n * (D + vStar)) -
          β ^ (n + 1) * k (n + 1) - β ^ (n + 1) * (vStar * θ (n + 1)) := by ring
      rw [hrhs_split, hθ_eq, hconst_eq] at hstep
      have hcomb : β ^ n * (θ₀ i * vStar - k n - vStar * θ n) +
          (β ^ n * k n + (β ^ (n + 1) * (θ₀ i * vStar) - β ^ n * (θ₀ i * vStar)) +
            β ^ n * (vStar * θ n) - β ^ (n + 1) * k (n + 1) - β ^ (n + 1) * (vStar * θ (n + 1))) =
          β ^ (n + 1) * (θ₀ i * vStar - k (n + 1) - vStar * θ (n + 1)) := by ring
      linarith
  have hbound : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (c t) - Real.log (cStar i)) ≤
      (β ^ N / cStar i) * (θ₀ i * vStar - k N - vStar * θ N) := fun N => by
    have hsum_log : ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (c t) - Real.log (cStar i)) ≤
        (1 / cStar i) * ∑ t ∈ Finset.range (N + 1), β ^ t * (c t - cStar i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hlog t
    have hmul := mul_le_mul_of_nonneg_left (htele N) (div_nonneg zero_le_one hcStar_pos.le)
    have hrhs : (1 / cStar i) * (β ^ N * (θ₀ i * vStar - k N - vStar * θ N)) =
        (β ^ N / cStar i) * (θ₀ i * vStar - k N - vStar * θ N) := by ring
    linarith
  refine ⟨hbound, fun L hL => ?_⟩
  have htop : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (c t) - Real.log (cStar i)) ≤
      (θ₀ i * vStar / cStar i) * β ^ N := fun N => by
    have h1 := hbound N
    have h2 : θ₀ i * vStar - k N - vStar * θ N ≤ θ₀ i * vStar := by
      have : 0 ≤ vStar * θ N := mul_nonneg hvStar_pos.le (hθ N)
      linarith [hk N]
    have h3 : (β ^ N / cStar i) * (θ₀ i * vStar - k N - vStar * θ N) ≤
        (β ^ N / cStar i) * (θ₀ i * vStar) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (pow_nonneg hβ0.le N) hcStar_pos.le)
    have h4 : (β ^ N / cStar i) * (θ₀ i * vStar) = (θ₀ i * vStar / cStar i) * β ^ N := by ring
    linarith
  have hlim0 : Tendsto (fun N : ℕ => (θ₀ i * vStar / cStar i) * β ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (θ₀ i * vStar / cStar i)
  exact le_of_tendsto_of_tendsto hL hlim0 (Eventually.of_forall htop)

end InfiniteHorizonStationary

end PerfectForesightOwnershipPath

#print axioms PerfectForesightOwnershipPath.PFHorizonEconomy.pf_bounded
#print axioms PerfectForesightOwnershipPath.PFHorizonEconomy.perfect_foresight_equilibrium_exists
#print axioms PerfectForesightOwnershipPath.perfect_foresight_storage_euler
#print axioms PerfectForesightOwnershipPath.perfect_foresight_equity_euler
#print axioms PerfectForesightOwnershipPath.backward_fundamental_equity_value
#print axioms PerfectForesightOwnershipPath.infinite_horizon_stationary_perfect_foresight
