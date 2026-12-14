import EquilibriumContinuity
import FixedPointTheorems.kakutani

/-! Stage 672 (draft): the market step when saving depends on prices (669's open item; 517's EIS ≠ 1 limit at the
market level).

Households `k` have incomes `y k > 0`. At budgets `B` (what each saves), the issue market is a Fisher market
(661/668): `FEq M B x q` says holdings `x ≥ 0` clear the unit supplies, prices `q ≥ 0`, each household spends at
most its budget, and nothing strictly cheaper than `B k` is better for `k` (by homogeneity this is the usual
optimality, `bang_per_buck`). With elasticity `ψ ≠ 1` the saving of `k` is `σ k (m k)`, a function of its
equilibrium certainty equivalent per unit spent `m k = M k (x k) / B k` (669: `σ k m = y k − c₀`).

(i)   `feq_closed`: the equilibrium conditions define a closed set (strict-budget optimality is closed).
(ii)  `x_le_one`, `sumq_le`, `value_upper`, `value_lower`: every equilibrium has holdings in `[0,1]`, prices summing
      to at most total budgets, and `B k μ k / Y ≤ M k (x k) ≤ μ k` (`μ k = M k 1`, `Y = Σ y`).
(iii) `bang_per_buck`: at an equilibrium, `M k z ≤ (M k (x k) / B k) · q·z` for every portfolio: exactly the bound
      669's `plan_optimal` needs, with `m k = M k (x k) / B k`.
(iv)  `market_step`: if equilibria exist at every budget vector in the box (661/668), their values are unique (662),
      and the saving functions are continuous and map the range of `m` into the box `[lo k, y k]`, then some budget
      vector is self-confirming: `B k = σ k (M k (x k) / B k)` for every `k` at an equilibrium `(x, q)`. Proof:
      continuity of the unique values (651 `cont_of_unique`, projection along the compact range of `(x, q)`), then
      Kakutani with a single-valued map.

With 669, each household's consumption `y k − B k` and holdings `x k` are then its optimal plan at prices `q`, so
the market step exists for every elasticity. The box condition `hbox` for 669's `σ` holds for a small enough `lo`
(on paper: for `ψ > 1` take `lo k ≤ σ k (μ k / Y)`; for `ψ < 1`, `σ k (m) ≥ c m^(ρψ)` with `ρψ ∈ (−1, 0)`, so
`lo ≤ (c' y)^(1/(1+ρψ))` works); it is a hypothesis in the Lean draft.
Not claimed: uniqueness of the step.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace EISMarket

variable {K J : Type*} [Fintype K] [Fintype J]

/-- Fisher equilibrium at budgets `B`, with strict-budget optimality. -/
def FEq (M : K → (J → ℝ) → ℝ) (B : K → ℝ) (x : K → J → ℝ) (q : J → ℝ) : Prop :=
  (∀ k j, 0 ≤ x k j) ∧ (∀ j, ∑ k, x k j = 1) ∧ (∀ j, 0 ≤ q j) ∧ (∀ k, ∑ j, q j * x k j ≤ B k) ∧
    ∀ k (z : J → ℝ), (∀ j, 0 ≤ z j) → ∑ j, q j * z j < B k → M k z ≤ M k (x k)

/-- A real `a` with `t a ≤ b` for all `t ∈ (0,1)` is at most `b`. -/
lemma le_of_forall_lt_one {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → t * a ≤ b) : a ≤ b := by
  by_contra hab
  push Not at hab
  have ha : 0 < a := by
    have := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  set r := b / a
  have hr : r < 1 := by rw [div_lt_one ha]; exact hab
  set t := (max r 0 + 1) / 2
  have ht0 : 0 < t := by have := le_max_right r 0; show 0 < (max r 0 + 1) / 2; linarith
  have ht1 : t < 1 := by
    have : max r 0 < 1 := max_lt hr (by norm_num)
    show (max r 0 + 1) / 2 < 1; linarith
  have htr : r < t := by have := le_max_left r 0; show r < (max r 0 + 1) / 2; linarith
  have := h t ht0 ht1
  have hb : b = r * a := by simp only [r]; field_simp
  nlinarith

/-- (i) The equilibrium set is closed. -/
theorem feq_closed {M : K → (J → ℝ) → ℝ} (hM : ∀ k, Continuous (M k)) :
    IsClosed {p : (K → ℝ) × ((K → J → ℝ) × (J → ℝ)) | FEq M p.1 p.2.1 p.2.2} := by
  have e : {p : (K → ℝ) × ((K → J → ℝ) × (J → ℝ)) | FEq M p.1 p.2.1 p.2.2} =
      (⋂ k, ⋂ j, {p | 0 ≤ p.2.1 k j}) ∩ (⋂ j, {p | ∑ k, p.2.1 k j = 1}) ∩ (⋂ j, {p | 0 ≤ p.2.2 j}) ∩
      (⋂ k, {p | ∑ j, p.2.2 j * p.2.1 k j ≤ p.1 k}) ∩
      (⋂ k, ⋂ z : J → ℝ, ⋂ (_ : ∀ j, 0 ≤ z j),
        ({p | p.1 k ≤ ∑ j, p.2.2 j * z j} ∪ {p | M k z ≤ M k (p.2.1 k)})) := by
    ext p
    simp only [FEq, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun k z hz => ?_⟩
      by_cases hc : ∑ j, p.2.2 j * z j < p.1 k
      · exact Or.inr (h5 k z hz hc)
      · exact Or.inl (not_lt.1 hc)
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      refine ⟨h1, h2, h3, h4, fun k z hz hc => ?_⟩
      rcases h5 k z hz with h | h
      · exact absurd hc (not_lt.2 h)
      · exact h
  rw [e]
  refine (((( isClosed_iInter fun k => isClosed_iInter fun j => ?_).inter
    (isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun j => ?_)).inter
    (isClosed_iInter fun k => ?_)).inter
    (isClosed_iInter fun k => isClosed_iInter fun z => isClosed_iInter fun _ => ?_)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · have hk := hM k
    refine (isClosed_le (by fun_prop) (by fun_prop)).union
      (isClosed_le continuous_const ?_)
    exact hk.comp (by fun_prop)

variable {M : K → (J → ℝ) → ℝ}

/-- (ii) Holdings are at most one. -/
lemma x_le_one {B : K → ℝ} {x : K → J → ℝ} {q : J → ℝ} (h : FEq M B x q) (k : K) (j : J) :
    x k j ≤ 1 := by
  have := single_le_sum (f := fun k' => x k' j) (fun k' _ => h.1 k' j) (mem_univ k)
  rw [h.2.1 j] at this; exact this

/-- (ii) Prices sum to at most total budgets. -/
lemma sumq_le {B : K → ℝ} {x : K → J → ℝ} {q : J → ℝ} (h : FEq M B x q) :
    ∑ j, q j ≤ ∑ k, B k := by
  calc ∑ j, q j = ∑ j, q j * ∑ k, x k j := sum_congr rfl fun j _ => by rw [h.2.1 j, mul_one]
    _ = ∑ k, ∑ j, q j * x k j := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ ≤ ∑ k, B k := sum_le_sum fun k _ => h.2.2.2.1 k

/-- (ii) Upper bound on values. -/
lemma value_upper (hmono : ∀ k (z z' : J → ℝ), (∀ j, 0 ≤ z j) → (∀ j, z j ≤ z' j) → M k z ≤ M k z')
    {B : K → ℝ} {x : K → J → ℝ} {q : J → ℝ} (h : FEq M B x q) (k : K) :
    M k (x k) ≤ M k (fun _ => 1) :=
  hmono k _ _ (h.1 k) (x_le_one h k)

omit [Fintype J] in
lemma smul_one_nonneg {t : ℝ} (ht : 0 ≤ t) : ∀ j : J, 0 ≤ (t • fun _ : J => (1 : ℝ)) j := fun j => by
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]; exact ht

/-- (ii) Lower bound on values. -/
lemma value_lower (hhom : ∀ k (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M k (t • z) = t * M k z)
    {Y : ℝ} (hY : 0 < Y) {B : K → ℝ} (hBY : ∑ k, B k ≤ Y) {x : K → J → ℝ} {q : J → ℝ}
    (h : FEq M B x q) {k : K} (hBk : 0 < B k) :
    B k * M k (fun _ => 1) / Y ≤ M k (x k) := by
  have hQ := (sumq_le h).trans hBY
  have hQ0 : 0 ≤ ∑ j, q j := sum_nonneg fun j _ => h.2.2.1 j
  refine le_of_forall_lt_one fun t ht0 ht1 => ?_
  set s := t * B k / Y with hs
  have hs0 : 0 < s := div_pos (mul_pos ht0 hBk) hY
  have hcost : ∑ j, q j * (s • fun _ : J => (1 : ℝ)) j < B k := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← sum_mul, mul_comm]
    calc s * ∑ j, q j ≤ s * Y := mul_le_mul_of_nonneg_left hQ hs0.le
      _ = t * B k := by rw [hs]; field_simp
      _ < B k := by nlinarith
  have := h.2.2.2.2 k _ (smul_one_nonneg hs0.le) hcost
  rw [hhom k _ s (fun _ => zero_le_one) hs0] at this
  calc t * (B k * M k (fun _ => 1) / Y) = s * M k (fun _ => 1) := by rw [hs]; ring
    _ ≤ M k (x k) := this

/-- (iii) At an equilibrium every portfolio returns at most `M k (x k) / B k` per unit spent. -/
theorem bang_per_buck (hhom : ∀ k (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M k (t • z) = t * M k z)
    {B : K → ℝ} {x : K → J → ℝ} {q : J → ℝ} (h : FEq M B x q) {k : K} (hBk : 0 < B k)
    {z : J → ℝ} (hz : ∀ j, 0 ≤ z j) :
    M k z ≤ M k (x k) / B k * ∑ j, q j * z j := by
  have hc0 : 0 ≤ ∑ j, q j * z j := sum_nonneg fun j _ => mul_nonneg (h.2.2.1 j) (hz j)
  have hsz : ∀ s : ℝ, 0 < s → ∀ j, 0 ≤ (s • z) j := fun s hs j => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hs.le (hz j)
  have hcs : ∀ s : ℝ, ∑ j, q j * (s • z) j = s * ∑ j, q j * z j := fun s => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rcases hc0.lt_or_eq with hc | hc
  · set c := ∑ j, q j * z j
    rw [div_mul_eq_mul_div, le_div_iff₀ hBk]
    refine le_of_forall_lt_one fun t ht0 ht1 => ?_
    have hs : 0 < t * B k / c := div_pos (mul_pos ht0 hBk) hc
    have hcost : ∑ j, q j * ((t * B k / c) • z) j < B k := by
      rw [hcs]; field_simp; nlinarith
    have := h.2.2.2.2 k _ (hsz _ hs) hcost
    rw [hhom k z _ hz hs] at this
    have e : t * (M k z * B k) = (t * B k / c * M k z) * c := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right this hc.le
  · rw [← hc, mul_zero]
    by_contra hpos
    push Not at hpos
    set s := (|M k (x k)| + 1) / M k z
    have hs : 0 < s := div_pos (by positivity) hpos
    have hcost : ∑ j, q j * (s • z) j < B k := by rw [hcs, ← hc, mul_zero]; exact hBk
    have := h.2.2.2.2 k _ (hsz s hs) hcost
    rw [hhom k z s hz hs] at this
    have e : s * M k z = |M k (x k)| + 1 := by simp only [s]; field_simp
    rw [e] at this
    linarith [le_abs_self (M k (x k))]

/-- Projection along a compact factor preserves closedness. -/
lemma proj_closed {T W : Type*} [TopologicalSpace T] [TopologicalSpace W] {C : Set (T × W)}
    (hC : IsClosed C) {Kw : Set W} (hK : IsCompact Kw) : IsClosed {t | ∃ w ∈ Kw, (t, w) ∈ C} := by
  have : CompactSpace Kw := isCompact_iff_compactSpace.1 hK
  have hc : Continuous fun p : T × Kw => (p.1, (p.2 : W)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hC' : IsClosed ((fun p : T × Kw => (p.1, (p.2 : W))) ⁻¹' C) := hC.preimage hc
  have e : {t | ∃ w ∈ Kw, (t, w) ∈ C} = Prod.fst '' ((fun p : T × Kw => (p.1, (p.2 : W))) ⁻¹' C) := by
    ext t
    constructor
    · rintro ⟨w, hw, htw⟩; exact ⟨(t, ⟨w, hw⟩), htw, rfl⟩
    · rintro ⟨⟨t', w⟩, htw, rfl⟩; exact ⟨w, w.2, htw⟩
  rw [e]; exact isClosedMap_fst_of_compactSpace _ hC'

/-- The box of budgets. -/
def box (lo y : K → ℝ) : Set (K → ℝ) := Set.pi univ fun k => Icc (lo k) (y k)

/-- The compact range of holdings and prices. -/
def XQ (K J : Type*) (Y : ℝ) : Set ((K → J → ℝ) × (J → ℝ)) :=
  (Set.pi univ fun _ : K => Set.pi univ fun _ : J => Icc (0 : ℝ) 1) ×ˢ (Set.pi univ fun _ : J => Icc (0 : ℝ) Y)

lemma in_XQ {Y : ℝ} {B : K → ℝ} (hBY : ∑ k, B k ≤ Y) {x : K → J → ℝ} {q : J → ℝ} (h : FEq M B x q) :
    (x, q) ∈ XQ K J Y := by
  refine ⟨fun k _ j _ => ⟨h.1 k j, x_le_one h k j⟩, fun j _ => ⟨h.2.2.1 j, ?_⟩⟩
  have := single_le_sum (f := q) (fun j _ => h.2.2.1 j) (mem_univ j)
  linarith [sumq_le h]

/-- (iv) The self-confirming market step. -/
theorem market_step [Nonempty K] (hM : ∀ k, Continuous (M k))
    (hhom : ∀ k (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M k (t • z) = t * M k z)
    (hmono : ∀ k (z z' : J → ℝ), (∀ j, 0 ≤ z j) → (∀ j, z j ≤ z' j) → M k z ≤ M k z')
    (hμ : ∀ k, 0 < M k (fun _ => 1))
    {lo y : K → ℝ} (hlo : ∀ k, 0 < lo k) (hly : ∀ k, lo k ≤ y k)
    (hexist : ∀ B ∈ box lo y, ∃ x q, FEq M B x q)
    (hval : ∀ B ∈ box lo y, ∀ x q x' q', FEq M B x q → FEq M B x' q' → ∀ k, M k (x k) = M k (x' k))
    {σ : K → ℝ → ℝ}
    (hσ : ∀ k, ContinuousOn (σ k) (Icc (M k (fun _ => 1) / ∑ i, y i) (M k (fun _ => 1) / lo k)))
    (hbox : ∀ k, ∀ m ∈ Icc (M k (fun _ => 1) / ∑ i, y i) (M k (fun _ => 1) / lo k),
      σ k m ∈ Icc (lo k) (y k)) :
    ∃ B ∈ box lo y, ∃ x q, FEq M B x q ∧ (∀ k, B k = σ k (M k (x k) / B k)) ∧
      ∀ k (z : J → ℝ), (∀ j, 0 ≤ z j) → M k z ≤ M k (x k) / B k * ∑ j, q j * z j := by
  set Y := ∑ i, y i with hYdef
  set s := box lo y with hsdef
  have hBpos : ∀ B ∈ s, ∀ k, 0 < B k := fun B hB k => (hlo k).trans_le (hB k (mem_univ k)).1
  have hBY : ∀ B ∈ s, ∑ k, B k ≤ Y := fun B hB => sum_le_sum fun k _ => (hB k (mem_univ k)).2
  have hY : 0 < Y := sum_pos (fun k _ => (hlo k).trans_le (hly k)) univ_nonempty
  choose xE qE hE using hexist
  let v : s → K → ℝ := fun B k => M k (xE B.1 B.2 k)
  have hvals : Continuous fun x : K → J → ℝ => fun k => M k (x k) :=
    continuous_pi fun k => (hM k).comp (continuous_apply k)
  have hXQ : IsCompact (XQ K J Y) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  let Eqv : s → (K → ℝ) → Prop := fun B w =>
    ∃ xq ∈ XQ K J Y, FEq M B.1 xq.1 xq.2 ∧ w = fun k => M k (xq.1 k)
  have hEc : IsClosed {p : s × (K → ℝ) | Eqv p.1 p.2} := by
    have hC : IsClosed {r : (s × (K → ℝ)) × ((K → J → ℝ) × (J → ℝ)) |
        FEq M r.1.1.1 r.2.1 r.2.2 ∧ r.1.2 = fun k => M k (r.2.1 k)} := by
      refine IsClosed.inter ?_ ?_
      · exact (feq_closed hM).preimage
          (f := fun r : (s × (K → ℝ)) × ((K → J → ℝ) × (J → ℝ)) => ((r.1.1 : K → ℝ), r.2))
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
      · exact isClosed_eq (continuous_snd.comp continuous_fst)
          (hvals.comp (continuous_fst.comp continuous_snd))
    exact proj_closed hC hXQ
  have hU : ∀ B w, Eqv B w ↔ w = v B := by
    intro B w
    constructor
    · rintro ⟨xq, -, hF, rfl⟩
      funext k
      exact hval B.1 B.2 _ _ _ _ hF (hE B.1 B.2) k
    · rintro rfl
      exact ⟨(xE B.1 B.2, qE B.1 B.2), in_XQ (hBY B.1 B.2) (hE B.1 B.2), hE B.1 B.2, rfl⟩
  have hKv : IsCompact ((fun x : K → J → ℝ => fun k => M k (x k)) ''
      (Set.pi univ fun _ : K => Set.pi univ fun _ : J => Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).image hvals
  have hfK : ∀ B, v B ∈ (fun x : K → J → ℝ => fun k => M k (x k)) ''
      (Set.pi univ fun _ : K => Set.pi univ fun _ : J => Icc (0 : ℝ) 1) :=
    fun B => ⟨xE B.1 B.2, (in_XQ (hBY B.1 B.2) (hE B.1 B.2)).1, rfl⟩
  have hv : Continuous v := EquilibriumContinuity.cont_of_unique hEc hU hKv hfK
  have harg : ∀ (B : s) k, v B k / B.1 k ∈ Icc (M k (fun _ => 1) / Y) (M k (fun _ => 1) / lo k) := by
    intro B k
    have hF := hE B.1 B.2
    have hB := hBpos B.1 B.2 k
    have hl := value_lower hhom hY (hBY B.1 B.2) hF hB
    rw [div_le_iff₀ hY] at hl
    have hu := value_upper hmono hF k
    have hlb := (B.2 k (mem_univ k)).1
    have hv0 : 0 ≤ M k (xE B.1 B.2 k) := by nlinarith [hμ k]
    constructor
    · rw [div_le_div_iff₀ hY hB]
      show M k (fun _ => 1) * B.1 k ≤ M k (xE B.1 B.2 k) * Y
      linarith [mul_comm (M k fun _ => 1) (B.1 k)]
    · rw [div_le_div_iff₀ hB (hlo k)]
      show M k (xE B.1 B.2 k) * lo k ≤ M k (fun _ => 1) * B.1 k
      nlinarith [hμ k]
  let Ψ : s → K → ℝ := fun B k => σ k (v B k / B.1 k)
  have hΨ : Continuous Ψ := continuous_pi fun k =>
    (hσ k).comp_continuous
      (((continuous_apply k).comp hv).div ((continuous_apply k).comp continuous_subtype_val)
        fun B => (hBpos B.1 B.2 k).ne')
      fun B => harg B k
  have hcvx : Convex ℝ s := convex_pi fun k _ => convex_Icc _ _
  have hcmp : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : s.Nonempty := ⟨lo, fun k _ => ⟨le_rfl, hly k⟩⟩
  have hgraph : closedGraph (fun B : s => ({Ψ B} : Set (K → ℝ))) := by
    show IsClosed {z : s × (K → ℝ) | z.2 ∈ ({Ψ z.1} : Set (K → ℝ))}
    simp only [mem_singleton_iff]
    exact isClosed_eq continuous_snd (hΨ.comp continuous_fst)
  obtain ⟨B, hB⟩ := kakutani_fixed_point s hcvx hcmp hne (fun B => ({Ψ B} : Set (K → ℝ))) hgraph
    fun B => ⟨fun w hw => by
      rw [mem_singleton_iff.1 hw]
      exact fun k _ => hbox k _ (harg B k), convex_singleton _, singleton_nonempty _⟩
  refine ⟨B.1, B.2, xE B.1 B.2, qE B.1 B.2, hE B.1 B.2, fun k => ?_,
    fun k z hz => bang_per_buck hhom (hE B.1 B.2) (hBpos B.1 B.2 k) hz⟩
  exact congrFun (mem_singleton_iff.1 hB) k

end EISMarket

end

#print axioms EISMarket.feq_closed
#print axioms EISMarket.bang_per_buck
#print axioms EISMarket.market_step
