import ArrowDebreuGeneral

/-!
# Stage 840: a sequential economy with a budget at every date

Stage 839 used one budget per household over all dated goods. That lets a household sell
a future good today, which is a forward sale and so a form of credit. This stage removes it.
Goods are dated, `D × G`. At every date `d` a household must pay for what it consumes at `d`
out of what it holds at `d`: its endowment at `d` and its share of every enterprise's
date-`d` net output. Ownership shares are the only thing that links dates. No household
lends, borrows, or sells forward, and no claim pays a fixed return.

An enterprise may need inputs before its output arrives. Its date-`d` net output can then be
negative, which is a capital call on its owners. The call is funded: each production plan
is bounded below by `-c j`, and every owner's endowment covers its share of the calls,
`∑ j, θ i j * c j s < ω i s`.

Proved:
* `joint_gnd`: a fixed point for prices in any compact convex set together with an
  allocation that may enter the budgets (Kakutani);
* `date_wealth_pos`: with funded capital calls, wealth at every date is positive;
* `bump_sum`: moving one date's prices to a single good changes the value of a bundle only
  through that date;
* `sequential_bounded`, `sequential_unbounded` and `sequential_equilibrium`: existence of
  prices `p`, with `p` restricted to every date in the price simplex, together with
  consumption and production such that every enterprise maximises the value of its plan,
  every household is optimal within its date-by-date budgets, and every market clears at
  every date.

Supplied: preferences, endowments, ownership shares, technologies and the capital-call
bounds. Enterprises maximise the sum of date values at prices normalised date by date.
Because no good is traded across dates, nothing in the economy fixes the relative price
level of two dates. That normalisation is therefore a convention. With several owners who
value dates differently, the enterprise objective is a choice and is not derived.

Not claimed: Pareto efficiency (with no trade across dates the equilibrium need not be
efficient), uniqueness, stability, and convergence of any adjustment process.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu

namespace SequentialEconomy

/-! ### A joint fixed point -/

section Joint
variable {S A : Type*} [Fintype S] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]

/-- Prices in `P` that give the largest value to the excess `n`. -/
def adjust (P : Set (S → ℝ)) (n : S → ℝ) : Set (S → ℝ) :=
  {q | q ∈ P ∧ ∀ q' ∈ P, (∑ s, q' s * n s) ≤ (∑ s, q s * n s)}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem adjust_nonempty (P : Set (S → ℝ)) (hPk : IsCompact P) (hPn : P.Nonempty)
    (n : S → ℝ) : (adjust P n).Nonempty := by
  have hcont : ContinuousOn (fun q : S → ℝ => ∑ s, q s * n s) P :=
    (continuous_finsetSum _ (fun s _ => (continuous_apply s).mul continuous_const)).continuousOn
  obtain ⟨q, hq, hmax⟩ := hPk.exists_isMaxOn hPn hcont
  exact ⟨q, hq, fun q' hq' => hmax hq'⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem adjust_convex (P : Set (S → ℝ)) (hPc : Convex ℝ P) (n : S → ℝ) :
    Convex ℝ (adjust P n) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨hPc ha.1 hb.1 hα hβ hαβ, fun q' hq' => ?_⟩
  have hlin : ∑ s, (α • a + β • b) s * n s
      = α * (∑ s, a s * n s) + β * (∑ s, b s * n s) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left (ha.2 q' hq') hα
  have h2 := mul_le_mul_of_nonneg_left (hb.2 q' hq') hβ
  have hsum : α * (∑ s, q' s * n s) + β * (∑ s, q' s * n s) = ∑ s, q' s * n s := by
    rw [← add_mul, hαβ, one_mul]
  linarith

/-- **Joint fixed point.** Prices range over a compact convex set `P`. A correspondence `Γ`
gives the allocations that agents choose when prices are `p` and the current allocation is
`a`. Its values lie in a compact convex set and it has a closed graph. Then some price `p`
and allocation `a` satisfy `a ∈ Γ (p, a)`, and `p` gives the excess `net a` the largest value
among all prices in `P`. -/
theorem joint_gnd (P : Set (S → ℝ)) (hPc : Convex ℝ P) (hPk : IsCompact P)
    (hPn : P.Nonempty) (K : Set A) (hKc : Convex ℝ K) (hKk : IsCompact K) (hKn : K.Nonempty)
    (net : A → S → ℝ) (hnet : Continuous net) (Γ : (S → ℝ) × A → Set A)
    (hΓsub : ∀ z, Γ z ⊆ K) (hΓc : ∀ z, Convex ℝ (Γ z)) (hΓn : ∀ z, (Γ z).Nonempty)
    (hΓcg : IsClosed {w : ((S → ℝ) × A) × A | w.2 ∈ Γ w.1}) :
    ∃ p ∈ P, ∃ a : A, a ∈ Γ (p, a) ∧
      ∀ q ∈ P, (∑ s, q s * net a s) ≤ (∑ s, p s * net a s) := by
  have hDcvx : Convex ℝ (P ×ˢ K) := hPc.prod hKc
  have hDcmp : IsCompact (P ×ˢ K) := hPk.prod hKk
  have hDne : (P ×ˢ K).Nonempty := hPn.prod hKn
  let Φ : (P ×ˢ K : Set ((S → ℝ) × A)) → Set ((S → ℝ) × A) :=
    fun z => adjust P (net z.1.2) ×ˢ Γ z.1
  have hΦval : ∀ z, Φ z ⊆ P ×ˢ K ∧ Convex ℝ (Φ z) ∧ (Φ z).Nonempty := fun z =>
    ⟨Set.prod_mono (fun q hq => hq.1) (hΓsub z.1), (adjust_convex P hPc _).prod (hΓc z.1),
      (adjust_nonempty P hPk hPn _).prod (hΓn z.1)⟩
  have hcg : closedGraph Φ := by
    have hq21 : Continuous (fun w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) => w.2.1) :=
      continuous_fst.comp continuous_snd
    have hq22 : Continuous (fun w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) => w.2.2) :=
      continuous_snd.comp continuous_snd
    have hz : Continuous
        (fun w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) => (w.1 : (S → ℝ) × A)) :=
      continuous_subtype_val.comp continuous_fst
    have hn : Continuous
        (fun w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) => net (w.1 : (S → ℝ) × A).2) :=
      hnet.comp (continuous_snd.comp hz)
    have h1 : IsClosed
        {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | w.2.1 ∈ P} :=
      hPk.isClosed.preimage hq21
    have h2 : IsClosed
        {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | ∀ q' ∈ P,
          (∑ s, q' s * net (w.1 : (S → ℝ) × A).2 s)
            ≤ (∑ s, w.2.1 s * net (w.1 : (S → ℝ) × A).2 s)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun q' => isClosed_iInter (fun _ => isClosed_le ?_ ?_))
      · exact continuous_finsetSum _ (fun s _ =>
          continuous_const.mul ((continuous_apply s).comp hn))
      · exact continuous_finsetSum _ (fun s _ =>
          ((continuous_apply s).comp hq21).mul ((continuous_apply s).comp hn))
    have h3 : IsClosed
        {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) |
          w.2.2 ∈ Γ (w.1 : (S → ℝ) × A)} :=
      hΓcg.preimage (hz.prodMk hq22)
    have heq : {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | w.2 ∈ Φ w.1}
        = ({w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | w.2.1 ∈ P}
            ∩ {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | ∀ q' ∈ P,
              (∑ s, q' s * net (w.1 : (S → ℝ) × A).2 s)
                ≤ (∑ s, w.2.1 s * net (w.1 : (S → ℝ) × A).2 s)})
          ∩ {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) |
              w.2.2 ∈ Γ (w.1 : (S → ℝ) × A)} := by
      ext w
      exact Iff.rfl
    show IsClosed {w : (P ×ˢ K : Set ((S → ℝ) × A)) × ((S → ℝ) × A) | w.2 ∈ Φ w.1}
    rw [heq]
    exact (h1.inter h2).inter h3
  obtain ⟨z, hz⟩ := kakutani_fixed_point (P ×ˢ K) hDcvx hDcmp hDne Φ hcg hΦval
  obtain ⟨⟨hp, hmax⟩, ha⟩ := hz
  exact ⟨(z.1 : (S → ℝ) × A).1, hp, (z.1 : (S → ℝ) × A).2, ha, hmax⟩

end Joint

/-! ### Prices date by date -/

section Blocks
variable {D G : Type*} [Fintype D] [Fintype G]

/-- Prices at date `d`. -/
def block (p : D × G → ℝ) (d : D) : G → ℝ := fun g => p (d, g)

/-- Value at date `d` of the date-`d` part of a bundle. -/
def vd (p : D × G → ℝ) (d : D) (x : D × G → ℝ) : ℝ := ∑ g, p (d, g) * x (d, g)

/-- Prices that lie in the simplex at every date. -/
def Pset (D G : Type*) [Fintype G] : Set (D × G → ℝ) :=
  {p | ∀ d, block p d ∈ priceSimplex G}

omit [Fintype D] in
theorem vd_eq_val (p x : D × G → ℝ) (d : D) : vd p d x = val (block p d) (block x d) := rfl

omit [Fintype D] [Fintype G] in
theorem continuous_block (d : D) : Continuous (fun p : D × G → ℝ => block p d) :=
  continuous_pi (fun g => continuous_apply (d, g))

omit [Fintype D] in
theorem vd_continuous (d : D) :
    Continuous (fun pr : (D × G → ℝ) × (D × G → ℝ) => vd pr.1 d pr.2) :=
  continuous_finsetSum _ (fun g _ =>
    ((continuous_apply (d, g)).comp continuous_fst).mul
      ((continuous_apply (d, g)).comp continuous_snd))

omit [Fintype D] in
theorem vd_lin (p a b : D × G → ℝ) (d : D) (α β : ℝ) :
    vd p d (α • a + β • b) = α * vd p d a + β * vd p d b := by
  simp only [vd, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype D] in
theorem vd_sub (p a b : D × G → ℝ) (d : D) : vd p d (a - b) = vd p d a - vd p d b := by
  simp only [vd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype D] in
theorem vd_sum {K : Type*} [Fintype K] (p : D × G → ℝ) (d : D) (f : K → D × G → ℝ) :
    vd p d (∑ k, f k) = ∑ k, vd p d (f k) := by
  simp only [vd, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype D] in
theorem Pset_closed : IsClosed (Pset D G) := by
  show IsClosed {p : D × G → ℝ | ∀ d, block p d ∈ priceSimplex G}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun d => priceSimplex_compact.isClosed.preimage (continuous_block d))

omit [Fintype D] in
theorem Pset_compact : IsCompact (Pset D G) := by
  refine (isCompact_univ_pi (fun _ : D × G => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    Pset_closed (fun p hp s _ => ⟨(hp s.1).1 s.2, ?_⟩)
  have h := Finset.single_le_sum (f := block p s.1) (fun g _ => (hp s.1).1 g)
    (Finset.mem_univ s.2)
  rw [(hp s.1).2] at h
  exact h

omit [Fintype D] in
theorem Pset_convex : Convex ℝ (Pset D G) := by
  intro p hp q hq a b ha hb hab d
  exact priceSimplex_convex (hp d) (hq d) ha hb hab

omit [Fintype D] in
theorem Pset_nonempty [Nonempty G] : (Pset D G).Nonempty := by
  obtain ⟨q, hq⟩ := priceSimplex_nonempty (S := G)
  exact ⟨fun s => q s.2, fun _ => hq⟩

variable [Nonempty G]

/-- Retraction onto `Pset`, date by date. -/
def retrP (p : D × G → ℝ) : D × G → ℝ := fun s => retr (block p s.1) s.2

omit [Fintype D] in
theorem retrP_mem (p : D × G → ℝ) : retrP p ∈ Pset D G := fun d => retr_mem (block p d)

omit [Fintype D] in
theorem retrP_fix (p : D × G → ℝ) (hp : p ∈ Pset D G) : retrP p = p := by
  funext s
  show retr (block p s.1) s.2 = p s
  rw [retr_fix _ (hp s.1)]
  rfl

omit [Fintype D] in
theorem retrP_continuous : Continuous (retrP : (D × G → ℝ) → D × G → ℝ) :=
  continuous_pi (fun s => (continuous_apply s.2).comp
    (retr_continuous.comp (continuous_block s.1)))

variable [DecidableEq D] [DecidableEq G]

/-- Prices `p` with date `d` moved entirely onto good `t`. -/
def bump (p : D × G → ℝ) (d : D) (t : G) : D × G → ℝ :=
  fun s => if s.1 = d then (if s.2 = t then 1 else 0) else p s

omit [Nonempty G] [Fintype D] in
theorem bump_mem (p : D × G → ℝ) (hp : p ∈ Pset D G) (d : D) (t : G) :
    bump p d t ∈ Pset D G := by
  intro d'
  by_cases h : d' = d
  · subst h
    refine ⟨fun g => ?_, ?_⟩
    · simp only [block, bump, ite_true]
      split_ifs <;> norm_num
    · simp [block, bump]
  · have e : block (bump p d t) d' = block p d' := by
      funext g
      simp [block, bump, h]
    rw [e]
    exact hp d'

omit [Nonempty G] in
theorem bump_sum (p n : D × G → ℝ) (d : D) (t : G) :
    ∑ s, bump p d t s * n s = ∑ s, p s * n s + (n (d, t) - vd p d n) := by
  have h1 : ∀ s : D × G, bump p d t s * n s
      = p s * n s + (if s.1 = d then ((if s.2 = t then (1:ℝ) else 0) - p s) * n s else 0) := by
    intro s
    unfold bump
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ d) h)]
  simp [vd, sub_mul, Finset.sum_sub_distrib]

end Blocks

/-! ### The sequential economy -/

/-- A private-ownership economy over dated goods with funded capital calls. -/
structure SeqEconomy (I J D G : Type*) [Fintype I] [Fintype J] [Fintype D] [Fintype G]
    extends Economy I J (D × G) where
  /-- Bound on what an enterprise may call from its owners at each date and good. -/
  c : J → D × G → ℝ
  Y_call : ∀ j, ∀ y ∈ Y j, ∀ s, -c j s ≤ y s
  funded : ∀ i s, ∑ j, θ i j * c j s < ω i s

namespace SeqEconomy

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D]
  [Nonempty G] [DecidableEq D] [DecidableEq G] (E : SeqEconomy I J D G)

/-- A production plan with every capital call capped at the funded bound. -/
def cl (c y : D × G → ℝ) : D × G → ℝ := fun s => max (y s) (-c s)

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] [Fintype D] [Fintype G] in
theorem cl_eq (c y : D × G → ℝ) (h : ∀ s, -c s ≤ y s) : cl c y = y :=
  funext (fun s => max_eq_left (h s))

/-- Wealth at date `d`: endowment plus dated dividends. -/
def W (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) (d : D) : ℝ :=
  vd (retrP z.1) d (E.ω i) + ∑ j, E.θ i j * vd (retrP z.1) d (cl (E.c j) (z.2 j))

omit [Nonempty D] [DecidableEq D] [DecidableEq G] in
theorem W_continuous (i : I) (d : D) :
    Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => E.W i z d) := by
  have hr : Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => retrP z.1) :=
    retrP_continuous.comp continuous_fst
  have hcl : ∀ j, Continuous
      (fun z : (D × G → ℝ) × (J → D × G → ℝ) => cl (E.c j) (z.2 j)) := fun j =>
    continuous_pi (fun s => ((continuous_apply s).comp
      ((continuous_apply j).comp continuous_snd)).max continuous_const)
  exact ((vd_continuous d).comp (hr.prodMk continuous_const)).add
    (continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((vd_continuous d).comp (hr.prodMk (hcl j)))))

omit [Nonempty D] [DecidableEq D] [DecidableEq G] [Nonempty G] in
/-- **Funded capital calls keep wealth positive at every date.** -/
theorem date_wealth_pos (i : I) (r : D × G → ℝ) (hr : r ∈ Pset D G)
    (y : J → D × G → ℝ) (d : D) :
    0 < vd r d (E.ω i) + ∑ j, E.θ i j * vd r d (cl (E.c j) (y j)) := by
  have hr0 : ∀ g, 0 ≤ r (d, g) := fun g => (hr d).1 g
  have h1 : ∀ j, -(∑ g, r (d, g) * E.c j (d, g)) ≤ vd r d (cl (E.c j) (y j)) := by
    intro j
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun g _ => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 g))
  have h2 : ∑ j, E.θ i j * -(∑ g, r (d, g) * E.c j (d, g))
      ≤ ∑ j, E.θ i j * vd r d (cl (E.c j) (y j)) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h1 j) (E.θ_nonneg i j))
  have h3 : 0 < ∑ g, r (d, g) * (E.ω i (d, g) - ∑ j, E.θ i j * E.c j (d, g)) :=
    val_pos (block r d) (hr d) (fun g => E.ω i (d, g) - ∑ j, E.θ i j * E.c j (d, g))
      (fun g => sub_pos.2 (E.funded i (d, g)))
  have e : ∑ g, ∑ j, r (d, g) * (E.θ i j * E.c j (d, g))
      = ∑ j, ∑ g, E.θ i j * (r (d, g) * E.c j (d, g)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun g _ => by ring))
  have h4 : ∑ g, r (d, g) * (E.ω i (d, g) - ∑ j, E.θ i j * E.c j (d, g))
      = vd r d (E.ω i) + ∑ j, E.θ i j * -(∑ g, r (d, g) * E.c j (d, g)) := by
    simp only [vd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_neg,
      Finset.sum_neg_distrib]
    rw [e]
    ring
  linarith

/-- Date-by-date budget with consumption bounded by `M`. -/
def bud (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) : Set (D × G → ℝ) :=
  {x | (∀ s, 0 ≤ x s ∧ x s ≤ E.M) ∧ ∀ d, vd (retrP z.1) d x ≤ E.W i z d}

omit [DecidableEq D] [DecidableEq G] in
theorem bud_closed (i : I) :
    IsClosed {pr : ((D × G → ℝ) × (J → D × G → ℝ)) × (D × G → ℝ) | pr.2 ∈ E.bud i pr.1} := by
  have h1 := box_closed E.M
    (fun pr : ((D × G → ℝ) × (J → D × G → ℝ)) × (D × G → ℝ) => pr.2) continuous_snd
  have h2 : IsClosed {pr : ((D × G → ℝ) × (J → D × G → ℝ)) × (D × G → ℝ) |
      ∀ d, vd (retrP pr.1.1) d pr.2 ≤ E.W i pr.1 d} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun d => isClosed_le
      ((vd_continuous d).comp
        ((retrP_continuous.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
      ((E.W_continuous i d).comp continuous_fst))
  exact h1.inter h2

omit [Nonempty D] [DecidableEq D] [DecidableEq G] in
theorem bud_lhc (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) (x : D × G → ℝ)
    (hx : x ∈ E.bud i z) (q : ℕ → (D × G → ℝ) × (J → D × G → ℝ))
    (hq : Tendsto q atTop (𝓝 z)) :
    ∃ w : ℕ → D × G → ℝ, (∀ n, w n ∈ E.bud i (q n)) ∧ Tendsto w atTop (𝓝 x) := by
  have hpos : ∀ z' d, 0 < E.W i z' d := fun z' d =>
    E.date_wealth_pos i _ (retrP_mem _) _ d
  refine ⟨fun n s => scale (E.W i (q n) s.1) (vd (retrP (q n).1) s.1 x) * x s,
    fun n => ⟨fun s => ⟨mul_nonneg (scale_nonneg _ _ (hpos _ _)) (hx.1 s).1, ?_⟩,
      fun d => ?_⟩, ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (scale_le_one (E.W i (q n) s.1) (vd (retrP (q n).1) s.1 x) (hpos _ _)) (hx.1 s).1
    have h' := (hx.1 s).2
    linarith
  · have hv : vd (retrP (q n).1) d
        (fun s => scale (E.W i (q n) s.1) (vd (retrP (q n).1) s.1 x) * x s)
        = scale (E.W i (q n) d) (vd (retrP (q n).1) d x) * vd (retrP (q n).1) d x := by
      simp only [vd, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [hv]
    exact scale_mul_le _ _ (hpos _ _)
  · rw [tendsto_pi_nhds]
    intro s
    have hW' : Tendsto (fun n => E.W i (q n) s.1) atTop (𝓝 (E.W i z s.1)) :=
      ((E.W_continuous i s.1).tendsto z).comp hq
    have hv' : Tendsto (fun n => vd (retrP (q n).1) s.1 x) atTop
        (𝓝 (vd (retrP z.1) s.1 x)) :=
      (((vd_continuous s.1).comp ((retrP_continuous.comp continuous_fst).prodMk
        continuous_const)).tendsto z).comp hq
    have hmax : max (vd (retrP z.1) s.1 x) (E.W i z s.1) = E.W i z s.1 :=
      max_eq_right (hx.2 s.1)
    have htt : Tendsto (fun n => scale (E.W i (q n) s.1) (vd (retrP (q n).1) s.1 x))
        atTop (𝓝 1) := by
      have h := hW'.div (hv'.max hW') (by rw [hmax]; exact (hpos z s.1).ne')
      rw [hmax, div_self (hpos z s.1).ne'] at h
      exact h
    have h := htt.mul_const (x s)
    rw [one_mul] at h
    exact h

/-- Optimal consumption within the date-by-date budgets. -/
def dem (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) : Set (D × G → ℝ) :=
  argmax (fun pr : ((D × G → ℝ) × (J → D × G → ℝ)) × (D × G → ℝ) => E.U i pr.2) (E.bud i) z

omit [DecidableEq D] [DecidableEq G] in
theorem dem_closed (i : I) :
    IsClosed {pr : ((D × G → ℝ) × (J → D × G → ℝ)) × (D × G → ℝ) | pr.2 ∈ E.dem i pr.1} :=
  argmax_closedGraph _ ((E.U_cont i).comp continuous_snd) _ (E.bud_closed i) (E.bud_lhc i)

omit [DecidableEq D] [DecidableEq G] in
theorem dem_nonempty (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) : (E.dem i z).Nonempty := by
  have hcl : IsClosed (E.bud i z) :=
    (E.bud_closed i).preimage (continuous_const.prodMk continuous_id)
  have hcmp : IsCompact (E.bud i z) :=
    (isCompact_univ_pi (fun _ : D × G => isCompact_Icc (a := (0:ℝ)) (b := E.M))).of_isClosed_subset
      hcl (fun x hx s _ => hx.1 s)
  have hne : (E.bud i z).Nonempty := by
    refine ⟨0, fun _ => ⟨le_rfl, E.M_nonneg⟩, fun d => ?_⟩
    have h0 : vd (retrP z.1) d (0 : D × G → ℝ) = 0 := by simp [vd]
    rw [h0]
    exact (E.date_wealth_pos i _ (retrP_mem _) _ d).le
  exact argmax_nonempty _ _ z hcmp hne (E.U_cont i)

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
theorem dem_convex (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) : Convex ℝ (E.dem i z) := by
  apply argmax_convex
  intro r a ha b hb α β hα hβ hαβ
  have ha2 : r ≤ E.U i a := ha.2
  have hb2 : r ≤ E.U i b := hb.2
  refine ⟨⟨fun s => ⟨?_, ?_⟩, fun d => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (ha.1.1 s).1) (mul_nonneg hβ (hb.1.1 s).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha.1.1 s).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1.1 s).2 hβ
    have h3 : α * E.M + β * E.M = E.M := by rw [← add_mul, hαβ, one_mul]
    linarith
  · rw [vd_lin]
    have h1 := mul_le_mul_of_nonneg_left (ha.1.2 d) hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1.2 d) hβ
    have h3 : α * E.W i z d + β * E.W i z d = E.W i z d := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact (E.U_qc i r ⟨Set.mem_univ a, ha2⟩ ⟨Set.mem_univ b, hb2⟩ hα hβ hαβ).2

/-- Choices of all agents at prices `z.1` and current allocation `z.2`. -/
def Γ (z : (D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) :
    Set ((I → D × G → ℝ) × (J → D × G → ℝ)) :=
  {x | ∀ i, x i ∈ E.dem i (z.1, z.2.2)} ×ˢ {y | ∀ j, y j ∈ supply (E.Y j) (retrP z.1)}

omit [DecidableEq D] [DecidableEq G] in
theorem Γ_closed : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
    ((I → D × G → ℝ) × (J → D × G → ℝ)) | w.2 ∈ E.Γ w.1} := by
  have h1 : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
      ((I → D × G → ℝ) × (J → D × G → ℝ)) | ∀ i, w.2.1 i ∈ E.dem i (w.1.1, w.1.2.2)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun i => ?_)
    have hf : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
        ((I → D × G → ℝ) × (J → D × G → ℝ)) => ((w.1.1, w.1.2.2), w.2.1 i)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    exact (E.dem_closed i).preimage hf
  have h2 : IsClosed {w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
      ((I → D × G → ℝ) × (J → D × G → ℝ)) | ∀ j, w.2.2 j ∈ supply (E.Y j) (retrP w.1.1)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun j => ?_)
    have hf : Continuous (fun w : ((D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) ×
        ((I → D × G → ℝ) × (J → D × G → ℝ)) => (retrP w.1.1, w.2.2 j)) :=
      (retrP_continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
    exact (supply_closedGraph (E.Y j) (E.Y_compact j).isClosed).preimage hf
  exact h1.inter h2

omit [DecidableEq D] [DecidableEq G] [Nonempty D] [Nonempty G] in
theorem Γ_sub (z : (D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) :
    E.Γ z ⊆ E.boxP :=
  fun _ hu => ⟨fun i _ s _ => (hu.1 i).1.1 s, fun j _ => (hu.2 j).1⟩

omit [DecidableEq D] [DecidableEq G] [Nonempty D] [Nonempty G] in
theorem Γ_convex (z : (D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) :
    Convex ℝ (E.Γ z) :=
  Convex.prod (fun _ hx _ hy _ _ ha hb hab i => E.dem_convex i _ (hx i) (hy i) ha hb hab)
    (fun _ hx _ hy _ _ ha hb hab j =>
      supply_convex (E.Y j) (E.Y_convex j) _ (hx j) (hy j) ha hb hab)

omit [DecidableEq D] [DecidableEq G] in
theorem Γ_nonempty (z : (D × G → ℝ) × ((I → D × G → ℝ) × (J → D × G → ℝ))) :
    (E.Γ z).Nonempty :=
  Set.Nonempty.prod
    ⟨fun i => (E.dem_nonempty i (z.1, z.2.2)).some,
      fun i => (E.dem_nonempty i (z.1, z.2.2)).some_mem⟩
    ⟨fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (retrP z.1)).some,
      fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (retrP z.1)).some_mem⟩

/-- **Sequential equilibrium with consumption bounded by `M`.** -/
theorem sequential_bounded :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s ∧ x i s ≤ E.M) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s ∧ x' s ≤ E.M) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  have hK : E.boxP.Nonempty :=
    ⟨(fun _ _ => 0, fun _ => 0), fun _ _ _ _ => ⟨le_rfl, E.M_nonneg⟩, fun j _ => E.Y_zero j⟩
  obtain ⟨p, hp, a, ha, hmax⟩ := joint_gnd (Pset D G) Pset_convex Pset_compact Pset_nonempty
    E.boxP E.boxP_convex E.boxP_compact hK E.net E.net_continuous E.Γ E.Γ_sub E.Γ_convex
    E.Γ_nonempty E.Γ_closed
  have hr := retrP_fix p hp
  obtain ⟨hx, hy⟩ := ha
  have hyY : ∀ j, a.2 j ∈ E.Y j := fun j => (hy j).1
  have hcl : ∀ j, cl (E.c j) (a.2 j) = a.2 j := fun j => cl_eq _ _ (E.Y_call j _ (hyY j))
  have hWp : ∀ i d, E.W i (p, a.2) d = vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j) := by
    intro i d
    show vd (retrP p) d (E.ω i) + ∑ j, E.θ i j * vd (retrP p) d (cl (E.c j) (a.2 j)) = _
    rw [hr]
    exact congrArg _ (Finset.sum_congr rfl (fun j _ => by rw [hcl j]))
  have hbud : ∀ i d, vd p d (a.1 i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j) := by
    intro i d
    have h := (hx i).1.2 d
    rw [hWp] at h
    have e : retrP (p, a.2).1 = p := hr
    rwa [e] at h
  -- per-date Walras law
  have hwal : ∀ d, vd p d (E.net a) ≤ 0 := by
    intro d
    have e : vd p d (E.net a)
        = ∑ i, vd p d (a.1 i) - ∑ i, vd p d (E.ω i) - ∑ j, vd p d (a.2 j) := by
      show vd p d (∑ i, a.1 i - ∑ i, E.ω i - ∑ j, a.2 j) = _
      rw [vd_sub, vd_sub, vd_sum, vd_sum, vd_sum]
    have hsum : ∑ i, vd p d (a.1 i)
        ≤ ∑ i, (vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (a.2 j)) :=
      Finset.sum_le_sum (fun i _ => hbud i d)
    rw [Finset.sum_add_distrib, E.share_sum (fun j => vd p d (a.2 j))] at hsum
    rw [e]
    linarith
  refine ⟨p, hp, a.1, a.2, fun j => ⟨hyY j, fun y' hy' => ?_⟩, fun i => ⟨(hx i).1.1, hbud i,
    fun x' hx'1 hx'2 => ?_⟩, fun s => ?_⟩
  · have h : val (retrP p) y' ≤ val (retrP p) (a.2 j) := (hy j).2 y' hy'
    rwa [hr] at h
  · refine (hx i).2 x' ⟨hx'1, fun d => ?_⟩
    rw [hWp]
    have e : retrP (p, a.2).1 = p := hr
    rw [e]
    exact hx'2 d
  · obtain ⟨d, t⟩ := s
    have h := hmax (bump p d t) (bump_mem p hp d t)
    rw [bump_sum] at h
    have h2 := hwal d
    have h3 : E.net a (d, t) ≤ 0 := by linarith
    rw [E.net_apply] at h3
    linarith

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] [Fintype D] in
theorem date_budget_lin (p : D × G → ℝ) (d : D) (x x' : D × G → ℝ) (w t : ℝ)
    (hx : vd p d x ≤ w) (hx' : vd p d x' ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vd p d ((1 - t) • x + t • x') ≤ w := by
  rw [vd_lin]
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ 1 - t)
  have h2 := mul_le_mul_of_nonneg_left hx' ht0
  linarith

/-- If the consumption bound exceeds everything attainable, it does not bind. -/
theorem sequential_unbounded
    (hM : ∀ y : J → D × G → ℝ, (∀ j, y j ∈ E.Y j) →
      ∀ s, ∑ i, E.ω i s + ∑ j, y j s + 1 ≤ E.M)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := E.sequential_bounded
  refine ⟨p, hp, x, y, hy, fun i => ⟨fun s => ((hx i).1 s).1, (hx i).2.1, ?_⟩, hf⟩
  intro x' hx'0 hx'b
  by_contra hcon
  have hlt : E.U i (x i) < E.U i x' := lt_of_not_ge hcon
  have hxM : ∀ s, x i s + 1 ≤ E.M := by
    intro s
    have h1 : x i s ≤ ∑ k, x k s :=
      Finset.single_le_sum (f := fun k => x k s) (fun k _ => ((hx k).1 s).1)
        (Finset.mem_univ i)
    have h2 := hf s
    have h3 := hM y (fun j => (hy j).1) s
    linarith
  obtain ⟨t, ht0, ht1, htM⟩ := small_step E.M (x i) x' hxM
  have hz := (hx i).2.2 ((1 - t) • x i + t • x')
    (fun s => ⟨by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) ((hx i).1 s).1) (mul_nonneg ht0.le (hx'0 s)),
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact htM s⟩)
    (fun d => date_budget_lin p d (x i) x' _ t ((hx i).2.1 d) (hx'b d) ht0.le ht1.le)
  exact absurd hz (not_le.2 (hss i (x i) x' hlt t ht0 ht1))

/-- **Sequential competitive equilibrium.** Every date has its own budget and its own
markets; ownership shares are the only link between dates; capital calls are funded.
Prices exist, normalised date by date, at which every enterprise maximises the value of its
plan, every household is optimal within its date-by-date budgets, and every market clears at
every date. -/
theorem sequential_equilibrium
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  obtain ⟨M', hM'0, hM'⟩ := E.toEconomy.exists_bound
  exact SeqEconomy.sequential_unbounded { E with M := M', M_nonneg := hM'0 } hM' hss

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
/-- At a sequential equilibrium an owner's date wealth stays positive even in a date when
enterprises call capital. -/
theorem owner_solvent_each_date (p : D × G → ℝ) (hp : p ∈ Pset D G) (y : J → D × G → ℝ)
    (hy : ∀ j, y j ∈ E.Y j) (i : I) (d : D) :
    0 < vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j) := by
  have h := E.date_wealth_pos i p hp y d
  rwa [Finset.sum_congr rfl (fun j _ => by rw [cl_eq _ _ (E.Y_call j _ (hy j))])] at h

end SeqEconomy

end SequentialEconomy

#print axioms SequentialEconomy.joint_gnd
#print axioms SequentialEconomy.vd_lin
#print axioms SequentialEconomy.vd_sum
#print axioms SequentialEconomy.Pset_compact
#print axioms SequentialEconomy.Pset_convex
#print axioms SequentialEconomy.retrP_fix
#print axioms SequentialEconomy.bump_mem
#print axioms SequentialEconomy.bump_sum
#print axioms SequentialEconomy.SeqEconomy.date_wealth_pos
#print axioms SequentialEconomy.SeqEconomy.bud_lhc
#print axioms SequentialEconomy.SeqEconomy.dem_closed
#print axioms SequentialEconomy.SeqEconomy.Γ_closed
#print axioms SequentialEconomy.SeqEconomy.sequential_bounded
#print axioms SequentialEconomy.SeqEconomy.sequential_unbounded
#print axioms SequentialEconomy.SeqEconomy.sequential_equilibrium
#print axioms SequentialEconomy.SeqEconomy.owner_solvent_each_date
