import DynamicIntegratedEconomy

/-!
# Stage 852: Intertemporal ownership liquidity and the Pareto-efficiency boundary

Stage 846 (`IntegratedOwnershipEconomy`) integrated voluntary household contributions, enterprise
production, fund ownership acquisition, physical claims reserves, and evidence-determined payouts
in one simultaneous equilibrium, and Stage 847 (`DynamicIntegratedEconomy`) proved that date-by-date
budgets can fail Pareto efficiency (`integrated_date_budgets_inefficient`).

Here we extend Stage 846 directly by adding **secondary ownership liquidity** — households may
freely buy or sell direct enterprise ownership shares `s i j ≥ 0` at date `d₀` at the endogenous
equity prices `v j`, alongside voluntary fund holdings `h i f ≥ 0`, with **no short selling**
(`0 ≤ s i j`), **no debt**, **no fixed interest rate**, and **no default**:

1. **Simultaneous liquid integrated equilibrium (`liquid_bounded`, `liquid_ownership_equilibrium`):**
   Extends Stage 846's Kakutani fixed point on `PFin D G J d₀` to household choices `(x i, h i, s i) ≥ 0`,
   clearing date-`d₀` goods, enterprise ownership (`∑ i, s i j + ∑ f, A f j ≤ 1`), and all later-date
   goods simultaneously, with enterprise return equations, funded reserves, IC evidence, and strict
   solvency at every date.
2. **Individual rationality and exact clearing (`liquid_individually_rational`,
   `liquid_strict_monotone_clearing`):**
   Every household weakly prefers the liquid ownership equilibrium to any autarkic consumption plan
   financed by retaining its initial endowment and founding shares `θ₀ i`; under strictly monotone
   preferences every goods price is strictly positive, every date budget binds, date-`d₀` goods clear
   with equality, and ownership satisfies complementary slackness.
3. **First Welfare Theorem from pure ownership liquidity (`liquid_ownership_pareto_efficient`):**
   When endogenous equity prices `v j` align with positive date weights `λ d` (`λ d₀ = 1`,
   `v j = ∑_{d ≠ d₀} λ d * vd p d (y j)`) across a spanning subset of enterprises where every
   household holds strictly interior ownership (`s i j > 0`), date-by-date budgets locally collapse
   to a single intertemporal value budget without introducing borrowing or shorting, and the
   equilibrium allocation is **globally Pareto efficient** among all physically feasible reallocations
   (holding reserve storage fixed).
4. **Capitalized efficiency witness (`capitalized_liquid_efficient_witness`):**
   A concrete 2-household, 2-date strictly concave (`uLog1`) economy with aggregate physical resources
   `(10, 10)` in which enterprise ownership (`Y = [0, 1] • (0, 8)`) supports an explicit interior
   liquid equilibrium (`s false = 7/8`, `s true = 1/8`, `x false = (2, 8)`, `x true = (8, 2)`) that
   strictly beats autarky for both households and is globally Pareto efficient.
5. **Two sharp failure counterexamples:**
   * **Inalienable future income (`inalienable_income_inefficient`):** the exact same preferences and
     total resources `(10, 10)` with the 8 date-1 units held as inalienable endowments (`Y = {0}`)
     instead of tradable enterprise ownership — every liquid equilibrium is strictly Pareto-dominated.
   * **Incomplete state span (`incomplete_span_inefficient`):** 3 dates (`d₀` plus two operating
     states) and 1 symmetric enterprise paying `(0, 2, 2)` — every liquid equilibrium is strictly
     Pareto-dominated because one asset cannot span asymmetric state-contingent transfers.

Not claimed: universal Pareto efficiency of liquid ownership equilibria when future income is
inalienable, ownership floors bind, or asset span is incomplete (disproved directly here); or
uniqueness / stability of the equilibrium.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy

namespace OwnershipLiquidityEfficiency

/-! ### Part 1: Simultaneous liquid integrated ownership equilibrium -/

/-- Full allocation tuple adding direct post-trade enterprise ownership `s : I → J → ℝ`. -/
abbrev LiqAlloc (I J F D G : Type*) :=
  (I → D × G → ℝ) × (I → F → ℝ) × (I → J → ℝ) × (J → D × G → ℝ) × (F → FundPlan J D G)

/-- Household choice triple `(x, h, s)` (consumption, voluntary fund shares, direct equity). -/
abbrev HHChoice (J F D G : Type*) := (D × G → ℝ) × (F → ℝ) × (J → ℝ)

section LiquidGE

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

/-- Net household spending at date `d` for choice `c = (x, h, s)` under environment `env`. -/
def liqSpend (E : OwnershipEconomy I J F D G) (env : OwnershipEconomy.Env I J F D G)
    (c : HHChoice J F D G) (d : D) : ℝ :=
  if d = E.d₀ then
    vd (pg (retrFin E.d₀ env.1)) E.d₀ c.1
      + (∑ f, E.qFund env.1 (env.2.2.2 f) * c.2.1 f)
      + ∑ j, ve (retrFin E.d₀ env.1) j * c.2.2 j
  else
    vd (pg (retrFin E.d₀ env.1)) d c.1
      - (∑ f, c.2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d)
      - ∑ j, c.2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqSpend_smul (E : OwnershipEconomy I J F D G) (env : OwnershipEconomy.Env I J F D G)
    (c : HHChoice J F D G) (d : D) (t : ℝ) :
    liqSpend E env (t • c) d = t * liqSpend E env c d := by
  unfold liqSpend
  split_ifs
  · have h1 : vd (pg (retrFin E.d₀ env.1)) E.d₀ (t • c).1
        = t * vd (pg (retrFin E.d₀ env.1)) E.d₀ c.1 := by
      simp only [vd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    have h2 : ∑ f, E.qFund env.1 (env.2.2.2 f) * (t • c).2.1 f
        = t * ∑ f, E.qFund env.1 (env.2.2.2 f) * c.2.1 f := by
      simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    have h3 : ∑ j, ve (retrFin E.d₀ env.1) j * (t • c).2.2 j
        = t * ∑ j, ve (retrFin E.d₀ env.1) j * c.2.2 j := by
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2, h3]; ring
  · have h1 : vd (pg (retrFin E.d₀ env.1)) d (t • c).1
        = t * vd (pg (retrFin E.d₀ env.1)) d c.1 := by
      simp only [vd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    have h2 : ∑ f, (t • c).2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d
        = t * ∑ f, c.2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d := by
      simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    have h3 : ∑ j, (t • c).2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0
        = t * ∑ j, c.2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0 := by
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2, h3]; ring

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqSpend_lin (E : OwnershipEconomy I J F D G) (env : OwnershipEconomy.Env I J F D G)
    (c₁ c₂ : HHChoice J F D G) (d : D) (α β : ℝ) :
    liqSpend E env (α • c₁ + β • c₂) d = α * liqSpend E env c₁ d + β * liqSpend E env c₂ d := by
  unfold liqSpend
  split_ifs
  · have h1 : vd (pg (retrFin E.d₀ env.1)) E.d₀ (α • c₁ + β • c₂).1
        = α * vd (pg (retrFin E.d₀ env.1)) E.d₀ c₁.1
          + β * vd (pg (retrFin E.d₀ env.1)) E.d₀ c₂.1 := vd_lin _ _ _ _ _ _
    have h2 : ∑ f, E.qFund env.1 (env.2.2.2 f) * (α • c₁ + β • c₂).2.1 f
        = α * (∑ f, E.qFund env.1 (env.2.2.2 f) * c₁.2.1 f)
          + β * (∑ f, E.qFund env.1 (env.2.2.2 f) * c₂.2.1 f) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    have h3 : ∑ j, ve (retrFin E.d₀ env.1) j * (α • c₁ + β • c₂).2.2 j
        = α * (∑ j, ve (retrFin E.d₀ env.1) j * c₁.2.2 j)
          + β * (∑ j, ve (retrFin E.d₀ env.1) j * c₂.2.2 j) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2, h3]; ring
  · have h1 : vd (pg (retrFin E.d₀ env.1)) d (α • c₁ + β • c₂).1
        = α * vd (pg (retrFin E.d₀ env.1)) d c₁.1
          + β * vd (pg (retrFin E.d₀ env.1)) d c₂.1 := vd_lin _ _ _ _ _ _
    have h2 : ∑ f, (α • c₁ + β • c₂).2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d
        = α * (∑ f, c₁.2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d)
          + β * (∑ f, c₂.2.1 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    have h3 : ∑ j, (α • c₁ + β • c₂).2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0
        = α * (∑ j, c₁.2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0)
          + β * (∑ j, c₂.2.2 j * max (vd (pg (retrFin E.d₀ env.1)) d (env.2.2.1 j)) 0) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2, h3]; ring

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqSpend_continuous (E : OwnershipEconomy I J F D G) (d : D) :
    Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => liqSpend E pr.1 pr.2 d) := by
  unfold liqSpend
  have hr : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => retrFin E.d₀ pr.1.1) :=
    (retrFin_continuous E.d₀).comp (continuous_fst.comp continuous_fst)
  have hpg : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pg (retrFin E.d₀ pr.1.1)) :=
    continuous_pg.comp hr
  split_ifs with hd
  · have h1 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        vd (pg (retrFin E.d₀ pr.1.1)) E.d₀ pr.2.1) :=
      (vd_continuous E.d₀).comp (hpg.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        ∑ f, E.qFund pr.1.1 (pr.1.2.2.2 f) * pr.2.2.1 f) :=
      continuous_finsetSum _ (fun f _ =>
        (E.continuous_qFund (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.1.1)
          (continuous_fst.comp continuous_fst)
          (fun pr => pr.1.2.2.2 f)
          ((continuous_apply f).comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul
        ((continuous_apply f).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    have h3 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        ∑ j, ve (retrFin E.d₀ pr.1.1) j * pr.2.2.2 j) :=
      continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp (continuous_ve.comp hr)).mul
        ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (h1.add h2).add h3
  · have h1 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        vd (pg (retrFin E.d₀ pr.1.1)) d pr.2.1) :=
      (vd_continuous d).comp (hpg.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        ∑ f, pr.2.2.1 f * E.fundDiv f pr.1.1 pr.1.2.2.1 (pr.1.2.2.2 f) d) :=
      continuous_finsetSum _ (fun f _ =>
        ((continuous_apply f).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
        (E.continuous_fundDiv f
          (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.1.1)
          (continuous_fst.comp continuous_fst)
          (fun pr => pr.1.2.2.1)
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
          (fun pr => pr.1.2.2.2 f)
          ((continuous_apply f).comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))) d))
    have h3 : Continuous (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
        ∑ j, pr.2.2.2 j * max (vd (pg (retrFin E.d₀ pr.1.1)) d (pr.1.2.2.1 j)) 0) :=
      continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        (((vd_continuous d).comp (hpg.prodMk
          ((continuous_apply j).comp (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).max continuous_const))
    exact (h1.sub h2).sub h3

/-- Bounded liquid household budget set (`x ∈ [0, M]`, `h ∈ [0, Mh]`, `s ∈ [0, 2]`). -/
def liqBud (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G) :
    Set (HHChoice J F D G) :=
  {c | (∀ s, 0 ≤ c.1 s ∧ c.1 s ≤ E.M) ∧ (∀ f, 0 ≤ c.2.1 f ∧ c.2.1 f ≤ E.Mh) ∧
    (∀ j, 0 ≤ c.2.2 j ∧ c.2.2 j ≤ 2) ∧
    ∀ d, liqSpend E env c d ≤ E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d}

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqBud_convex (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G) :
    Convex ℝ (liqBud E i env) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨fun s => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun d => ?_⟩
  · exact add_nonneg (mul_nonneg hα (ha.1 s).1) (mul_nonneg hβ (hb.1 s).1)
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha.1 s).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1 s).2 hβ
    have h3 : α * E.M + β * E.M = E.M := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact add_nonneg (mul_nonneg hα (ha.2.1 f).1) (mul_nonneg hβ (hb.2.1 f).1)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha.2.1 f).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.2.1 f).2 hβ
    have h3 : α * E.Mh + β * E.Mh = E.Mh := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact add_nonneg (mul_nonneg hα (ha.2.2.1 j).1) (mul_nonneg hβ (hb.2.2.1 j).1)
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha.2.2.1 j).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hb.2.2.1 j).2 hβ
    linarith
  · rw [liqSpend_lin]
    have h1 := mul_le_mul_of_nonneg_left (ha.2.2.2 d) hα
    have h2 := mul_le_mul_of_nonneg_left (hb.2.2.2 d) hβ
    have h3 : α * E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d
        + β * E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d
        = E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d := by rw [← add_mul, hαβ, one_mul]
    linarith

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem liqBud_closed (E : OwnershipEconomy I J F D G) (i : I) :
    IsClosed {pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G | pr.2 ∈ liqBud E i pr.1} := by
  have : Nonempty (D × G) := ⟨(E.d₀, Classical.arbitrary G)⟩
  have h1 := box_closed E.M
    (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.2.1)
    (continuous_fst.comp continuous_snd)
  have h2 := box_closed E.Mh
    (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.2.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h3 := box_closed (2 : ℝ)
    (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.2.2.2)
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h4 : IsClosed {pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G |
      ∀ d, liqSpend E pr.1 pr.2 d ≤ E.Wbase i pr.1.1 pr.1.2.1 pr.1.2.2.1 pr.1.2.2.2 d} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun d => isClosed_le (liqSpend_continuous E d) ?_)
    exact E.continuous_Wbase i
      (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => pr.1.1)
      (continuous_fst.comp continuous_fst)
      (fun pr => pr.1.2.1) (continuous_fst.comp (continuous_snd.comp continuous_fst))
      (fun pr => pr.1.2.2.1)
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
      (fun pr => pr.1.2.2.2)
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))) d
  exact h1.inter (h2.inter (h3.inter h4))

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqBud_lhc (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G)
    (c : HHChoice J F D G) (hc : c ∈ liqBud E i env)
    (q : ℕ → OwnershipEconomy.Env I J F D G) (hq : Tendsto q atTop (𝓝 env)) :
    ∃ w : ℕ → HHChoice J F D G, (∀ n, w n ∈ liqBud E i (q n)) ∧ Tendsto w atTop (𝓝 c) := by
  have : Nonempty D := ⟨E.d₀⟩
  have hpos : ∀ (env' : OwnershipEconomy.Env I J F D G) (d : D), 0 < E.Wbase i env'.1 env'.2.1 env'.2.2.1 env'.2.2.2 d :=
    fun env' d => E.Wbase_pos i env'.1 env'.2.1 env'.2.2.1 env'.2.2.2 d
  let sc : ℕ → D → ℝ := fun n d =>
    scale (E.Wbase i (q n).1 (q n).2.1 (q n).2.2.1 (q n).2.2.2 d) (liqSpend E (q n) c d)
  let lam : ℕ → ℝ := fun n => Finset.univ.inf' Finset.univ_nonempty (sc n)
  have hlam0 : ∀ n, 0 ≤ lam n := fun n =>
    Finset.le_inf' Finset.univ_nonempty (sc n) (fun d _ => scale_nonneg _ _ (hpos (q n) d))
  have hlam1 : ∀ n, lam n ≤ 1 := fun n =>
    (Finset.inf'_le (sc n) (Finset.mem_univ E.d₀)).trans (scale_le_one _ _ (hpos (q n) E.d₀))
  refine ⟨fun n => lam n • c, fun n =>
    ⟨fun s => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun d => ?_⟩, ?_⟩
  · exact mul_nonneg (hlam0 n) (hc.1 s).1
  · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hlam1 n) (hc.1 s).1
    linarith [(hc.1 s).2]
  · exact mul_nonneg (hlam0 n) (hc.2.1 f).1
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hlam1 n) (hc.2.1 f).1
    linarith [(hc.2.1 f).2]
  · exact mul_nonneg (hlam0 n) (hc.2.2.1 j).1
  · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hlam1 n) (hc.2.2.1 j).1
    linarith [(hc.2.2.1 j).2]
  · rw [liqSpend_smul]
    by_cases hs : liqSpend E (q n) c d ≤ 0
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (hlam0 n) hs
      linarith [hpos (q n) d]
    · push Not at hs
      have hle : lam n ≤ sc n d := Finset.inf'_le (sc n) (Finset.mem_univ d)
      have h1 := mul_le_mul_of_nonneg_right hle hs.le
      exact h1.trans (scale_mul_le _ _ (hpos (q n) d))
  · have hlam_tend : Tendsto lam atTop (𝓝 1) := by
      refine tendsto_finset_inf' Finset.univ Finset.univ_nonempty sc (fun d _ => ?_)
      have hWc : Continuous (fun e : OwnershipEconomy.Env I J F D G => E.Wbase i e.1 e.2.1 e.2.2.1 e.2.2.2 d) :=
        E.continuous_Wbase i
          (fun e : OwnershipEconomy.Env I J F D G => e.1) continuous_fst
          (fun e => e.2.1) (continuous_fst.comp continuous_snd)
          (fun e => e.2.2.1) (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (fun e => e.2.2.2) (continuous_snd.comp (continuous_snd.comp continuous_snd)) d
      have hW' : Tendsto (fun n => E.Wbase i (q n).1 (q n).2.1 (q n).2.2.1 (q n).2.2.2 d)
          atTop (𝓝 (E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d)) :=
        (hWc.tendsto env).comp hq
      have hSc : Continuous (fun e : OwnershipEconomy.Env I J F D G => liqSpend E e c d) := by
        change Continuous ((fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G =>
          liqSpend E pr.1 pr.2 d) ∘ (fun e : OwnershipEconomy.Env I J F D G => (e, c)))
        exact (liqSpend_continuous E d).comp (continuous_id.prodMk continuous_const)
      have hS' : Tendsto (fun n => liqSpend E (q n) c d) atTop (𝓝 (liqSpend E env c d)) :=
        (hSc.tendsto env).comp hq
      have hmax : max (liqSpend E env c d) (E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d)
          = E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d := max_eq_right (hc.2.2.2 d)
      have h := hW'.div (hS'.max hW') (by rw [hmax]; exact (hpos env d).ne')
      rwa [hmax, div_self (hpos env d).ne'] at h
    have h1 : Tendsto (fun n => (lam n • c).1) atTop (𝓝 c.1) :=
      tendsto_pi_nhds.2 (fun s => by
        have h := hlam_tend.mul (tendsto_const_nhds (x := c.1 s))
        rwa [one_mul] at h)
    have h2 : Tendsto (fun n => (lam n • c).2.1) atTop (𝓝 c.2.1) :=
      tendsto_pi_nhds.2 (fun f => by
        have h := hlam_tend.mul (tendsto_const_nhds (x := c.2.1 f))
        rwa [one_mul] at h)
    have h3 : Tendsto (fun n => (lam n • c).2.2) atTop (𝓝 c.2.2) :=
      tendsto_pi_nhds.2 (fun j => by
        have h := hlam_tend.mul (tendsto_const_nhds (x := c.2.2 j))
        rwa [one_mul] at h)
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)

/-- Optimal liquid household choices `(x, h, s)`. -/
def liqDem (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G) :
    Set (HHChoice J F D G) :=
  argmax (fun pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G => E.U i pr.2.1) (liqBud E i) env

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem liqDem_closed (E : OwnershipEconomy I J F D G) (i : I) :
    IsClosed {pr : OwnershipEconomy.Env I J F D G × HHChoice J F D G | pr.2 ∈ liqDem E i pr.1} :=
  argmax_closedGraph _ ((E.U_cont i).comp (continuous_fst.comp continuous_snd)) _
    (liqBud_closed E i) (liqBud_lhc E i)

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem liqDem_nonempty (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G) :
    (liqDem E i env).Nonempty := by
  have hcl : IsClosed (liqBud E i env) :=
    (liqBud_closed E i).preimage (Continuous.prodMk (continuous_const (y := env)) continuous_id)
  have hbox : IsCompact ((Set.pi Set.univ (fun _ : D × G => Set.Icc (0 : ℝ) E.M)) ×ˢ
      ((Set.pi Set.univ (fun _ : F => Set.Icc (0 : ℝ) E.Mh)) ×ˢ
        (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 2)))) :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc)))
  have hcmp : IsCompact (liqBud E i env) :=
    hbox.of_isClosed_subset hcl (fun c hc => ⟨fun s _ => hc.1 s, fun f _ => hc.2.1 f, fun j _ => hc.2.2.1 j⟩)
  have hne : (liqBud E i env).Nonempty := by
    refine ⟨0, fun _ => ⟨le_rfl, E.M_nonneg⟩, fun _ => ⟨le_rfl, E.Mh_nonneg⟩,
      fun _ => ⟨le_rfl, by norm_num⟩, fun d => ?_⟩
    have h0 : liqSpend E env 0 d = 0 := by unfold liqSpend; split_ifs <;> simp [vd]
    rw [h0]
    exact (E.Wbase_pos i env.1 env.2.1 env.2.2.1 env.2.2.2 d).le
  exact argmax_nonempty _ _ env hcmp hne ((E.U_cont i).comp continuous_fst)

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqDem_convex (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G) :
    Convex ℝ (liqDem E i env) := by
  apply argmax_convex
  intro r a ha b hb α β hα hβ hαβ
  refine ⟨liqBud_convex E i env ha.1 hb.1 hα hβ hαβ, ?_⟩
  exact (E.U_qc i r ⟨Set.mem_univ a.1, ha.2⟩ ⟨Set.mem_univ b.1, hb.2⟩ hα hβ hαβ).2

/-- Compact convex product box for `LiqAlloc`. -/
def liqBox (E : OwnershipEconomy I J F D G) : Set (LiqAlloc I J F D G) :=
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : D × G => Set.Icc (0 : ℝ) E.M))) ×ˢ
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : F => Set.Icc (0 : ℝ) E.Mh))) ×ˢ
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 2))) ×ˢ
  (Set.pi Set.univ (fun j : J => E.Y j)) ×ˢ
  (Set.pi Set.univ (fun f : F => E.fundBox f))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem liqBox_convex (E : OwnershipEconomy I J F D G) : Convex ℝ (liqBox E) :=
  (convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc 0 E.M))).prod
    ((convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc 0 E.Mh))).prod
      ((convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc 0 2))).prod
        ((convex_pi (fun j _ => E.Y_convex j)).prod
          (convex_pi (fun f _ => E.fundBox_convex f)))))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem liqBox_compact (E : OwnershipEconomy I J F D G) : IsCompact (liqBox E) :=
  (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
    ((isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
      ((isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
        ((isCompact_univ_pi (fun j => E.Y_compact j)).prod
          (isCompact_univ_pi (fun f => E.fundBox_compact f)))))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem liqBox_nonempty (E : OwnershipEconomy I J F D G) : (liqBox E).Nonempty :=
  ⟨(0, 0, 0, 0, fun f => (0, 0, 0)),
    fun _ _ _ _ => ⟨le_rfl, E.M_nonneg⟩,
    fun _ _ _ _ => ⟨le_rfl, E.Mh_nonneg⟩,
    fun _ _ _ _ => ⟨le_rfl, by norm_num⟩,
    fun j _ => E.Y_zero j,
    fun f _ => ⟨fun _ => ⟨le_rfl, (E.K_pos f).le⟩, fun _ _ => ⟨le_rfl, (E.K_pos f).le⟩,
      ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Excess demand vector across dated goods and enterprise ownership shares (including `∑ i, s i j`). -/
def liqNet (E : OwnershipEconomy I J F D G) (a : LiqAlloc I J F D G) : ((D × G) ⊕ J) → ℝ :=
  fun k => match k with
    | Sum.inl (d, g) =>
      if d = E.d₀ then
        (∑ i, a.1 i (E.d₀, g))
          + (∑ f, (∑ i, a.2.1 i f) * ∑ d' ∈ E.laterDates, (a.2.2.2.2 f).2.1 d' g)
          - (∑ i, E.ω i (E.d₀, g)) - ∑ j, a.2.2.2.1 j (E.d₀, g)
      else
        (∑ i, a.1 i (d, g))
          - (∑ i, E.ω i (d, g)) - (∑ j, a.2.2.2.1 j (d, g))
          - ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2.2 f).2.1 d g
    | Sum.inr j =>
      (∑ i, a.2.2.1 i j) + (∑ f, (∑ i, a.2.1 i f) * (a.2.2.2.2 f).1 j) - 1

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem liqNet_continuous (E : OwnershipEconomy I J F D G) : Continuous (liqNet E) := by
  refine continuous_pi (fun k => ?_)
  cases k with
  | inl dg =>
    obtain ⟨d, g⟩ := dg
    by_cases hd : d = E.d₀
    · subst hd
      simp only [liqNet, ite_true]
      have hx : Continuous (fun a : LiqAlloc I J F D G => ∑ i, a.1 i (E.d₀, g)) :=
        continuous_finsetSum _ (fun i _ => (continuous_apply (E.d₀, g)).comp
          ((continuous_apply i).comp continuous_fst))
      have hr : Continuous (fun a : LiqAlloc I J F D G =>
          ∑ f, (∑ i, a.2.1 i f) * ∑ d' ∈ E.laterDates, (a.2.2.2.2 f).2.1 d' g) :=
        continuous_finsetSum _ (fun f _ =>
          (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
          (continuous_finsetSum _ (fun d' _ => (continuous_apply g).comp
            ((continuous_apply d').comp (continuous_fst.comp (continuous_snd.comp
              ((continuous_apply f).comp (continuous_snd.comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))))
      have hy : Continuous (fun a : LiqAlloc I J F D G => ∑ j, a.2.2.2.1 j (E.d₀, g)) :=
        continuous_finsetSum _ (fun j _ => (continuous_apply (E.d₀, g)).comp
          ((continuous_apply j).comp (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      exact ((hx.add hr).sub continuous_const).sub hy
    · simp only [liqNet, hd, ite_false]
      have hx : Continuous (fun a : LiqAlloc I J F D G => ∑ i, a.1 i (d, g)) :=
        continuous_finsetSum _ (fun i _ => (continuous_apply (d, g)).comp
          ((continuous_apply i).comp continuous_fst))
      have hy : Continuous (fun a : LiqAlloc I J F D G => ∑ j, a.2.2.2.1 j (d, g)) :=
        continuous_finsetSum _ (fun j _ => (continuous_apply (d, g)).comp
          ((continuous_apply j).comp (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      have hr : Continuous (fun a : LiqAlloc I J F D G =>
          ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2.2 f).2.1 d g) :=
        continuous_finsetSum _ (fun f _ =>
          (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
          ((continuous_apply g).comp ((continuous_apply d).comp (continuous_fst.comp
            (continuous_snd.comp ((continuous_apply f).comp (continuous_snd.comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))))
      exact ((hx.sub continuous_const).sub hy).sub hr
  | inr j =>
    simp only [liqNet]
    have hs : Continuous (fun a : LiqAlloc I J F D G => ∑ i, a.2.2.1 i j) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    have ha : Continuous (fun a : LiqAlloc I J F D G =>
        ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2.2 f).1 j) :=
      continuous_finsetSum _ (fun f _ =>
        (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
        ((continuous_apply j).comp (continuous_fst.comp ((continuous_apply f).comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
    exact (hs.add ha).sub continuous_const

/-- Simultaneous best-response correspondence for the liquid integrated economy. -/
def liqΓ (E : OwnershipEconomy I J F D G) (w : (((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) :
    Set (LiqAlloc I J F D G) :=
  {a | (∀ i, (a.1 i, a.2.1 i, a.2.2.1 i) ∈ liqDem E i (w.1, w.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2)) ∧
       (∀ j, a.2.2.2.1 j ∈ supply (E.Y j) (pg (retrFin E.d₀ w.1))) ∧
       (∀ f, a.2.2.2.2 f ∈ E.fundDem f (w.1, w.2.2.2.2.1))}

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqΓ_sub (E : OwnershipEconomy I J F D G) (w : (((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) :
    liqΓ E w ⊆ liqBox E := fun _ ha =>
  ⟨fun i _ s _ => (ha.1 i).1.1 s,
   fun i _ f _ => (ha.1 i).1.2.1 f,
   fun i _ j _ => (ha.1 i).1.2.2.1 j,
   fun j _ => (ha.2.1 j).1,
   fun f _ => E.fundFeas_sub_box f w.1 (ha.2.2 f).1⟩

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem liqΓ_convex (E : OwnershipEconomy I J F D G)
    (w : (((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) : Convex ℝ (liqΓ E w) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨fun i => ?_, fun j => ?_, fun f => ?_⟩
  · have h := liqDem_convex E i (w.1, w.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2) (ha.1 i) (hb.1 i) hα hβ hαβ
    exact h
  · exact supply_convex (E.Y j) (E.Y_convex j) _ (ha.2.1 j) (hb.2.1 j) hα hβ hαβ
  · exact E.fundDem_convex f (w.1, w.2.2.2.2.1) (ha.2.2 f) (hb.2.2 f) hα hβ hαβ

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem liqΓ_nonempty (E : OwnershipEconomy I J F D G)
    (w : (((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) : (liqΓ E w).Nonempty := by
  have hx : ∀ i, ∃ c, c ∈ liqDem E i (w.1, w.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2) :=
    fun i => liqDem_nonempty E i _
  have hy : ∀ j, ∃ y, y ∈ supply (E.Y j) (pg (retrFin E.d₀ w.1)) :=
    fun j => supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ _
  have hu : ∀ f, ∃ u, u ∈ E.fundDem f (w.1, w.2.2.2.2.1) :=
    fun f => E.fundDem_nonempty f _
  choose c hc using hx
  choose y hy using hy
  choose u hu using hu
  exact ⟨(fun i => (c i).1, fun i => (c i).2.1, fun i => (c i).2.2, y, u), hc, hy, hu⟩

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem liqΓ_closed (E : OwnershipEconomy I J F D G) :
    IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G |
      pr.2 ∈ liqΓ E pr.1} := by
  have h1 : IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G |
      ∀ i, (pr.2.1 i, pr.2.2.1 i, pr.2.2.2.1 i)
        ∈ liqDem E i (pr.1.1, pr.1.2.2.1, pr.1.2.2.2.2.1, pr.1.2.2.2.2.2)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun i => ?_)
    have henv : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G =>
        (pr.1.1, pr.1.2.2.1, pr.1.2.2.2.2.1, pr.1.2.2.2.2.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
              (continuous_snd.comp (continuous_snd.comp continuous_fst))))).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
              (continuous_snd.comp (continuous_snd.comp continuous_fst)))))))
    have hch : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G =>
        (pr.2.1 i, pr.2.2.1 i, pr.2.2.2.1 i)) :=
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          ((continuous_apply i).comp (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    exact (liqDem_closed E i).preimage (henv.prodMk hch)
  have h2 : IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G |
      ∀ j, pr.2.2.2.2.1 j ∈ supply (E.Y j) (pg (retrFin E.d₀ pr.1.1))} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun j => ?_)
    have hf : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G =>
        (pg (retrFin E.d₀ pr.1.1), pr.2.2.2.2.1 j)) :=
      (continuous_pg.comp ((retrFin_continuous E.d₀).comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    exact (supply_closedGraph (E.Y j) (E.Y_compact j).isClosed).preimage hf
  have h3 : IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G |
      ∀ f, pr.2.2.2.2.2 f ∈ E.fundDem f (pr.1.1, pr.1.2.2.2.2.1)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun f => ?_)
    have hf : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × LiqAlloc I J F D G) × LiqAlloc I J F D G =>
        ((pr.1.1, pr.1.2.2.2.2.1), pr.2.2.2.2.2 f)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).prodMk
        ((continuous_apply f).comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    exact (E.fundDem_closed f).preimage hf
  exact h1.inter (h2.inter h3)

/-- Compact equilibrium tuple for the liquid integrated ownership economy. -/
abbrev LiqEqTuple (I J F D G : Type*) :=
  (((D × G) ⊕ J) → ℝ) × (I → D × G → ℝ) × (I → F → ℝ) × (I → J → ℝ) ×
    (J → D × G → ℝ) × (F → FundPlan J D G)

/-- Full unbounded equilibrium predicate for a liquid integrated ownership economy. -/
def IsLiquidEq (E : OwnershipEconomy I J F D G) (z : LiqEqTuple I J F D G) : Prop :=
  let pv := z.1
  let x := z.2.1
  let h := z.2.2.1
  let s := z.2.2.2.1
  let y := z.2.2.2.2.1
  let u := z.2.2.2.2.2
  let p := pg pv
  let v := ve pv
  let H : F → ℝ := fun f => ∑ i, h i f
  let q : F → ℝ := fun f =>
    (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
  let B : F → ℝ := fun f => ∑ i, q f * h i f
  let A : F → J → ℝ := fun f j => H f * (u f).1 j
  let R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
  let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
  let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
  let divF : F → D → ℝ := fun f d =>
    (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
  pv ∈ PFin D G J E.d₀ ∧
  (∀ j, y j ∈ E.Y j ∧ (∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧ 0 ≤ val p (y j) ∧
    (∀ d, d ≠ E.d₀ → 0 ≤ vd p d (y j)) ∧
    (0 < callV (fun d => vd p d (y j)) →
      (ret (fun d => vd p d (y j)) - 1) * callV (fun d => vd p d (y j)) = val p (y j) ∧
      1 ≤ ret (fun d => vd p d (y j)))) ∧
  (∀ f, (u f ∈ E.fundFeas f pv ∧ ∀ u' ∈ E.fundFeas f pv, E.fundObj f pv y u' ≤ E.fundObj f pv y (u f)) ∧
    B f = (∑ j, v j * A f j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d)) ∧
  (∀ f d, d ≠ E.d₀ → H f * (honP f d + falL f d) ≤ val (blockD pv d) (R f d) ∧ 0 ≤ divF f d) ∧
  (∀ f, (∀ d, d ≠ E.d₀ →
      ClaimsIncentive.gain (1 - E.αe f (u f).2.2) (val (blockD pv d) (E.Lfal f d))
        (val (blockD pv d) (E.Kstk f d)) ≤ 0 ∧
      H f * (honP f d + falL f d + divF f d)
        = (∑ j, A f j * vd p d (y j)) + val (blockD pv d) (R f d)) ∧
    (0 < B f →
      let R_f := (H f * ∑ d ∈ E.laterDates, divF f d) / B f
      (R_f - 1) * B f = (H f * ∑ d ∈ E.laterDates, divF f d) - B f ∧
      ∀ i, R_f * (q f * h i f) = h i f * ∑ d ∈ E.laterDates, divF f d)) ∧
  (∀ i, (∀ dg, 0 ≤ x i dg) ∧ (∀ f, 0 ≤ h i f) ∧ (∀ j, 0 ≤ s i j) ∧
    (vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
      ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
    (∀ d, d ≠ E.d₀ → vd p d (x i)
      ≤ vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
        + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
    (∀ (x' : D × G → ℝ) (h' : F → ℝ) (s' : J → ℝ),
      (∀ dg, 0 ≤ x' dg) → (∀ f, 0 ≤ h' f) → (∀ j, 0 ≤ s' j) →
      (vd p E.d₀ x' + (∑ f, q f * h' f) + (∑ j, v j * s' j)
        ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) →
      (∀ d, d ≠ E.d₀ → vd p d x'
        ≤ vd p d (E.ω i) + (∑ j, s' j * vd p d (y j))
          + ∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) →
      E.U i x' ≤ E.U i (x i)) ∧
    0 < vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) ∧
    (∀ d, d ≠ E.d₀ → 0 < vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
      + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))) ∧
  (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, R f d g)
    ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
  (∀ j, (∑ i, s i j) + (∑ f, A f j) ≤ 1) ∧
  (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
    ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, R f d g)

omit [Nonempty I] in
/-- **Bounded liquid integrated equilibrium:** existence on `[0, M] × [0, Mh] × [0, 2]` via `joint_gnd`. -/
theorem liquid_bounded (E : OwnershipEconomy I J F D G) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ x : I → D × G → ℝ, ∃ h : I → F → ℝ, ∃ s : I → J → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let v := ve pv
      let H : F → ℝ := fun f => ∑ i, h i f
      let q : F → ℝ := fun f =>
        (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
      let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
      let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
      let divF : F → D → ℝ := fun f d =>
        (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ f, u f ∈ E.fundFeas f pv ∧ ∀ u' ∈ E.fundFeas f pv, E.fundObj f pv y u' ≤ E.fundObj f pv y (u f)) ∧
      (∀ i, (∀ dg, 0 ≤ x i dg ∧ x i dg ≤ E.M) ∧ (∀ f, 0 ≤ h i f ∧ h i f ≤ E.Mh) ∧
        (∀ j, 0 ≤ s i j ∧ s i j ≤ 2) ∧
        (vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
        (∀ d, d ≠ E.d₀ → vd p d (x i)
          ≤ vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
            + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
        (∀ (x' : D × G → ℝ) (h' : F → ℝ) (s' : J → ℝ),
          (∀ dg, 0 ≤ x' dg ∧ x' dg ≤ E.M) → (∀ f, 0 ≤ h' f ∧ h' f ≤ E.Mh) →
          (∀ j, 0 ≤ s' j ∧ s' j ≤ 2) →
          (vd p E.d₀ x' + (∑ f, q f * h' f) + (∑ j, v j * s' j)
            ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) →
          (∀ d, d ≠ E.d₀ → vd p d x'
            ≤ vd p d (E.ω i) + (∑ j, s' j * vd p d (y j))
              + ∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) →
          E.U i x' ≤ E.U i (x i))) ∧
      (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, H f * ∑ d ∈ E.laterDates, (u f).2.1 d g)
        ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
      (∀ j, (∑ i, s i j) + (∑ f, H f * (u f).1 j) ≤ 1) ∧
      (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, H f * (u f).2.1 d g) := by
  obtain ⟨pv, hpv, a, ha, hmax⟩ := joint_gnd (PFin D G J E.d₀) (PFin_convex E.d₀)
    (PFin_compact E.d₀) (PFin_nonempty E.d₀) (liqBox E) (liqBox_convex E) (liqBox_compact E)
    (liqBox_nonempty E) (liqNet E) (liqNet_continuous E) (liqΓ E) (liqΓ_sub E) (liqΓ_convex E)
    (liqΓ_nonempty E) (liqΓ_closed E)
  have hret : retrFin E.d₀ pv = pv := retrFin_fix E.d₀ pv hpv
  obtain ⟨hx, hy, hu⟩ := ha
  set x := a.1
  set h := a.2.1
  set s := a.2.2.1
  set y := a.2.2.2.1
  set u := a.2.2.2.2
  have hy_opt : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val (pg pv) y' ≤ val (pg pv) (y j) := fun j => by
    have h1 := hy j; rwa [hret] at h1
  have hop_nn : ∀ j d, d ≠ E.d₀ → 0 ≤ vd (pg pv) d (y j) := fun j d hd =>
    E.op_val_nonneg hpv (hy_opt j).1 (hy_opt j).2 hd
  have hcl : ∀ j, E.cl₀ j (y j) = block (y j) E.d₀ := fun j => E.cl₀_eq j (y j) (hy_opt j).1
  have hH_eq : ∀ f, OwnershipEconomy.fundScale h f = ∑ i, h i f := fun f =>
    Finset.sum_congr rfl (fun i _ => max_eq_left ((hx i).1.2.1 f).1)
  have hq_eq : ∀ f, E.qFund pv (u f)
      = (∑ j, ve pv j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d) := by
    intro f; unfold OwnershipEconomy.qFund; rw [hret]; congr 1
    · exact Finset.sum_congr rfl (fun j _ => by rw [max_eq_left ((hu f).1.1 j)])
    · exact Finset.sum_congr rfl (fun d _ => congrArg (val _) (funext (fun g =>
        max_eq_left ((hu f).1.2.1 d g))))
  have hhon_eq : ∀ f d, E.honPay f pv (u f).2.2 d
      = (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d) := by
    intro f d; unfold OwnershipEconomy.honPay
    have hb := E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1
    rw [hret, OwnershipEconomy.clamp01_eq hb.1 hb.2]
  have hfal_eq : ∀ f d, E.falseLeak f pv (u f).2.2 d
      = E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d) := by
    intro f d; unfold OwnershipEconomy.falseLeak
    have ha' := E.αe_bounds f (u f).2.2 (hu f).1.2.2.2.1
    rw [hret, OwnershipEconomy.clamp01_eq ha'.1 ha'.2]
  have hres_cov : ∀ f d, d ≠ E.d₀ →
      E.honPay f pv (u f).2.2 d + E.falseLeak f pv (u f).2.2 d ≤ val (blockD pv d) ((u f).2.1 d) := by
    intro f d hd
    have hrr := (hu f).1.2.2.2.2.2.2 d (E.mem_laterDates.2 hd)
    unfold OwnershipEconomy.resRes at hrr; rw [hret] at hrr
    rw [hhon_eq f d, hfal_eq f d]
    have hβ0 := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).1
    have hLh0 : 0 ≤ val (blockD pv d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g))
    nlinarith
  have hdiv_eq : ∀ f d, d ≠ E.d₀ → E.fundDiv f pv y (u f) d
      = (∑ j, (u f).1 j * vd (pg pv) d (y j))
        + (val (blockD pv d) ((u f).2.1 d)
          - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
          - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)) := by
    intro f d hd; unfold OwnershipEconomy.fundDiv OwnershipEconomy.resSurplus; rw [hret]; congr 1
    · exact Finset.sum_congr rfl (fun j _ => by
        rw [max_eq_left ((hu f).1.1 j), max_eq_left (hop_nn j d hd)])
    · have hc := hres_cov f d hd
      rw [max_eq_left (by linarith), hhon_eq f d, hfal_eq f d]
  have hW0_eq : ∀ i, E.W0 i pv y
      = vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j)) := by
    intro i; unfold OwnershipEconomy.W0; rw [hret]
    have h1 : val (blockD pv E.d₀) (block (E.ω i) E.d₀) = vd (pg pv) E.d₀ (E.ω i) := rfl
    rw [h1]; congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hcl j]; rfl)
  have hWd_eq : ∀ i d, E.Wd i pv h u d
      = vd (pg pv) d (E.ω i) +
        ∑ f, (∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)) := by
    intro i d; unfold OwnershipEconomy.Wd; rw [hret]
    have h1 : val (blockD pv d) (block (E.ω i) d) = vd (pg pv) d (E.ω i) := rfl
    rw [h1]; congr 1
    exact Finset.sum_congr rfl (fun f _ => by rw [hH_eq f, hhon_eq f d])
  have hbud0 : ∀ i, vd (pg pv) E.d₀ (x i)
        + (∑ f, ((∑ j, ve pv j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f)
        + (∑ j, ve pv j * s i j)
      ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j)) := by
    intro i
    have hb := (hx i).1.2.2.2 E.d₀
    unfold liqSpend OwnershipEconomy.Wbase at hb
    simp only [ite_true] at hb
    rw [hret, hW0_eq i] at hb
    have hq' : ∑ f, E.qFund pv (u f) * h i f
        = ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f :=
      Finset.sum_congr rfl (fun f _ => by rw [hq_eq f])
    linarith
  have hbudD : ∀ i d, d ≠ E.d₀ → vd (pg pv) d (x i)
      ≤ vd (pg pv) d (E.ω i) + (∑ j, s i j * vd (pg pv) d (y j)) +
        ∑ f, ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
          + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)))) := by
    intro i d hd
    have hb := (hx i).1.2.2.2 d
    unfold liqSpend OwnershipEconomy.Wbase at hb
    simp only [hd, ite_false] at hb
    rw [hret, hWd_eq i d] at hb
    have hd' : ∑ f, h i f * E.fundDiv f pv y (u f) d
        = ∑ f, h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))) :=
      Finset.sum_congr rfl (fun f _ => by rw [hdiv_eq f d hd])
    have hs' : ∑ j, s i j * max (vd (pg pv) d (y j)) 0 = ∑ j, s i j * vd (pg pv) d (y j) :=
      Finset.sum_congr rfl (fun j _ => by rw [max_eq_left (hop_nn j d hd)])
    rw [hd', hs'] at hb
    rw [Finset.sum_add_distrib]
    linarith
  -- Step 1: Date-d₀ Walras's law (goods at d₀ + enterprise ownership)
  have hwal0 : vd0 E.d₀ pv (liqNet E a) ≤ 0 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbud0 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hθ : ∑ i, ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))
        = (∑ j, ve pv j) + ∑ j, vd (pg pv) E.d₀ (y j) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j, ∑ i, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))
          = ve pv j + vd (pg pv) E.d₀ (y j) := fun j => by
        rw [← Finset.sum_mul, E.θ₀_sum j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    have hvs : ∑ i, ∑ j, ve pv j * s i j = ∑ j, ve pv j * ∑ i, s i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    have hfh : ∑ i, ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
        = (∑ j, ve pv j * ∑ f, (∑ i, h i f) * (u f).1 j)
          + ∑ g, pv (Sum.inl (E.d₀, g)) *
            ∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g := by
      rw [Finset.sum_comm]
      have hf1 : ∀ f, ∑ i, ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
          = ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * ∑ i, h i f := fun f => by
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun f _ => hf1 f)]
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun f _ => by rw [← Finset.sum_mul]; ring)
      · have hr1 : ∀ f, (∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * ∑ i, h i f
            = ∑ g, pv (Sum.inl (E.d₀, g)) * ((∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g) := by
          intro f; unfold val blockD
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [← Finset.mul_sum]; ring
        rw [Finset.sum_congr rfl (fun f _ => hr1 f), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.mul_sum]
    have hvd0 : vd0 E.d₀ pv (liqNet E a)
        = (∑ i, vd (pg pv) E.d₀ (x i))
          + (∑ g, pv (Sum.inl (E.d₀, g)) *
              ∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g)
          - (∑ i, vd (pg pv) E.d₀ (E.ω i)) - (∑ j, vd (pg pv) E.d₀ (y j))
          + (∑ j, ve pv j * ∑ i, s i j)
          + (∑ j, ve pv j * ∑ f, (∑ i, h i f) * (u f).1 j) - ∑ j, ve pv j := by
      unfold vd0 liqNet vd pg ve
      simp only [ite_true, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_one]
      have hx' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ i, x i (E.d₀, g)
          = ∑ i, ∑ g, pv (Sum.inl (E.d₀, g)) * x i (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hω' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ i, E.ω i (E.d₀, g)
          = ∑ i, ∑ g, pv (Sum.inl (E.d₀, g)) * E.ω i (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hy' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ j, y j (E.d₀, g)
          = ∑ j, ∑ g, pv (Sum.inl (E.d₀, g)) * y j (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      rw [hx', hω', hy']; ring
    linarith
  -- Step 2: Date-d₀ clearing for goods and enterprise ownership
  have hclear0G : ∀ g, (∑ i, x i (E.d₀, g))
        + (∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g) := by
    intro g
    have hb := hmax (bump0G E.d₀ pv g) (bump0G_mem E.d₀ pv hpv g)
    rw [bump0G_sum] at hb
    have hnet : liqNet E a (Sum.inl (E.d₀, g)) ≤ 0 := by linarith
    unfold liqNet at hnet; simp only [ite_true] at hnet; linarith
  have hclear0J : ∀ j, (∑ i, s i j) + (∑ f, (∑ i, h i f) * (u f).1 j) ≤ 1 := by
    intro j
    have hb := hmax (bump0J E.d₀ pv j) (bump0J_mem E.d₀ pv hpv j)
    rw [bump0J_sum] at hb
    have hnet : liqNet E a (Sum.inr j) ≤ 0 := by linarith
    unfold liqNet at hnet; linarith
  -- Step 3: Later-date Walras's law (using enterprise ownership clearing + op_val_nonneg)
  have hwalD : ∀ d, d ≠ E.d₀ → vdD pv (liqNet E a) d ≤ 0 := by
    intro d hd
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbudD i d hd)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hs_sum : ∑ i, ∑ j, s i j * vd (pg pv) d (y j)
        = ∑ j, (∑ i, s i j) * vd (pg pv) d (y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    have hfund_sum : ∑ i, ∑ f,
          ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + (val (blockD pv d) ((u f).2.1 d)
                - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))
        ≤ (∑ j, (∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j))
          + ∑ f, (∑ i, h i f) * val (blockD pv d) ((u f).2.1 d) := by
      rw [Finset.sum_comm]
      have hperF : ∀ f, ∑ i,
            ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
              + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
                + (val (blockD pv d) ((u f).2.1 d)
                  - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                  - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))
          = (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + val (blockD pv d) ((u f).2.1 d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)) := by
        intro f
        rw [Finset.sum_add_distrib]
        have hγ : ∑ i, (∑ k, h k f) * E.γ i f d *
              ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            = (∑ k, h k f) * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)) := by
          have hrw : ∀ i, (∑ k, h k f) * E.γ i f d *
                ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
              = E.γ i f d * ((∑ k, h k f) *
                ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))) := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => hrw i), ← Finset.sum_mul, E.γ_sum f d, one_mul]
        rw [hγ, ← Finset.sum_mul]; ring
      rw [Finset.sum_congr rfl (fun f _ => hperF f)]
      have hdrop : ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d)
            - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))
          ≤ ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d)) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        have hH0 : 0 ≤ ∑ k, h k f := Finset.sum_nonneg (fun k _ => ((hx k).1.2.1 f).1)
        have hfl0 : 0 ≤ E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d) := by
          rw [← hfal_eq f d]; exact E.falseLeak_nonneg f pv (u f).2.2 hd
        nlinarith
      have hrearr : ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d))
          = (∑ j, (∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j))
            + ∑ f, (∑ k, h k f) * val (blockD pv d) ((u f).2.1 d) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun f _ => by ring)
      linarith
    have hown_le : (∑ j, (∑ i, s i j) * vd (pg pv) d (y j))
        + (∑ j, (∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j))
        ≤ ∑ j, vd (pg pv) d (y j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 : ((∑ i, s i j) + ∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j)
          ≤ 1 * vd (pg pv) d (y j) :=
        mul_le_mul_of_nonneg_right (hclear0J j) (hop_nn j d hd)
      linarith
    have hvdD : vdD pv (liqNet E a) d
        = (∑ i, vd (pg pv) d (x i)) - (∑ i, vd (pg pv) d (E.ω i)) - (∑ j, vd (pg pv) d (y j))
          - ∑ f, (∑ i, h i f) * val (blockD pv d) ((u f).2.1 d) := by
      unfold vdD liqNet vd pg val blockD
      simp only [hd, ite_false, mul_sub, Finset.sum_sub_distrib]
      have hx' : ∑ g, pv (Sum.inl (d, g)) * ∑ i, x i (d, g)
          = ∑ i, ∑ g, pv (Sum.inl (d, g)) * x i (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hω' : ∑ g, pv (Sum.inl (d, g)) * ∑ i, E.ω i (d, g)
          = ∑ i, ∑ g, pv (Sum.inl (d, g)) * E.ω i (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hy' : ∑ g, pv (Sum.inl (d, g)) * ∑ j, y j (d, g)
          = ∑ j, ∑ g, pv (Sum.inl (d, g)) * y j (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hr' : ∑ g, pv (Sum.inl (d, g)) * ∑ f, (∑ i, h i f) * (u f).2.1 d g
          = ∑ f, (∑ i, h i f) * ∑ g, pv (Sum.inl (d, g)) * (u f).2.1 d g := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => by ring))
      rw [hx', hω', hy', hr']
    linarith
  -- Step 4: Later-date goods clearing
  have hclearD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g := by
    intro d hd g
    have hb := hmax (bumpD pv d g) (bumpD_mem E.d₀ pv hpv hd g)
    rw [bumpD_sum pv (liqNet E a) d g] at hb
    have hnet : liqNet E a (Sum.inl (d, g)) ≤ 0 := by linarith [hwalD d hd]
    unfold liqNet at hnet; simp only [hd, ite_false] at hnet; linarith
  refine ⟨pv, hpv, x, h, s, y, u, hy_opt, hu, fun i => ⟨(hx i).1.1, (hx i).1.2.1, (hx i).1.2.2.1,
    hbud0 i, hbudD i, fun x' h' s' hx' hh' hs' hb0 hbD => ?_⟩, hclear0G, hclear0J, hclearD⟩
  refine (hx i).2 (x', h', s') ⟨hx', hh', hs', fun d => ?_⟩
  by_cases hd : d = E.d₀
  · subst hd
    unfold liqSpend OwnershipEconomy.Wbase
    simp only [ite_true]
    rw [hret, hW0_eq i]
    have hq' : ∑ f, E.qFund pv (u f) * h' f
        = ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h' f :=
      Finset.sum_congr rfl (fun f _ => by rw [hq_eq f])
    linarith
  · unfold liqSpend OwnershipEconomy.Wbase
    simp only [hd, ite_false]
    rw [hret, hWd_eq i d]
    have hd' : ∑ f, h' f * E.fundDiv f pv y (u f) d
        = ∑ f, h' f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))) :=
      Finset.sum_congr rfl (fun f _ => by rw [hdiv_eq f d hd])
    have hs' : ∑ j, s' j * max (vd (pg pv) d (y j)) 0 = ∑ j, s' j * vd (pg pv) d (y j) :=
      Finset.sum_congr rfl (fun j _ => by rw [max_eq_left (hop_nn j d hd)])
    rw [hd', hs']
    have hbD' := hbD d hd
    rw [Finset.sum_add_distrib] at hbD'
    linarith

omit [Nonempty I] in
/-- **Main existence theorem (Stage 852):** every `OwnershipEconomy` with semistrictly quasi-concave
household utilities admits an unbounded simultaneous liquid integrated ownership equilibrium with
secondary enterprise-ownership trading (`s i j ≥ 0`, no shorting, no debt), voluntary fund holdings,
funded physical reserves, IC evidence payouts, strict solvency, and joint market clearing. -/
theorem liquid_ownership_equilibrium (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ z : LiqEqTuple I J F D G, IsLiquidEq E z := by
  obtain ⟨M', Mh', hM'0, hMh'0, hBnd⟩ := E.exists_bounds
  let E' : OwnershipEconomy I J F D G := { E with M := M', M_nonneg := hM'0, Mh := Mh', Mh_nonneg := hMh'0 }
  obtain ⟨pv, hpv, x, h, s, y, u, hy, hu, hx, hc0G, hc0J, hcD⟩ := liquid_bounded E'
  have hlaterE : E'.laterDates = E.laterDates := rfl
  simp only [hlaterE] at hx hc0G
  have hret : retrFin E.d₀ pv = pv := retrFin_fix E.d₀ pv hpv
  set p := pg pv
  set v := ve pv
  let H : F → ℝ := fun f => ∑ i, h i f
  let q : F → ℝ := fun f =>
    (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
  let B : F → ℝ := fun f => ∑ i, q f * h i f
  let A : F → J → ℝ := fun f j => H f * (u f).1 j
  let R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
  let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
  let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
  let divF : F → D → ℝ := fun f d =>
    (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
  have hval_nn : ∀ j, 0 ≤ val p (y j) := fun j => by
    have h0 := (hy j).2 0 (E.Y_zero j)
    have hv0 : val p (0 : D × G → ℝ) = 0 := by simp [val]
    linarith
  have hop_nn : ∀ j d, d ≠ E.d₀ → 0 ≤ vd p d (y j) := fun j d hd =>
    E.op_val_nonneg hpv (hy j).1 (hy j).2 hd
  have hH0 : ∀ f, 0 ≤ H f := fun f => Finset.sum_nonneg (fun i _ => ((hx i).2.1 f).1)
  have hHK : ∀ f, H f * E.K f ≤ (Fintype.card J : ℝ)
      + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) := by
    intro f
    have h1 : H f * (∑ j, (u f).1 j) ≤ (Fintype.card J : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j, H f * (u f).1 j
          ≤ ∑ j, ((∑ i, s i j) + ∑ f', H f' * (u f').1 j) := Finset.sum_le_sum (fun j _ => by
            have hs0 : 0 ≤ ∑ i, s i j := Finset.sum_nonneg (fun i _ => ((hx i).2.2.1 j).1)
            have hf0 : H f * (u f).1 j ≤ ∑ f', H f' * (u f').1 j :=
              Finset.single_le_sum (f := fun f' => H f' * (u f').1 j)
                (fun f' _ => mul_nonneg (hH0 f') ((hu f').1.1 j)) (Finset.mem_univ f)
            linarith)
        _ ≤ ∑ _ : J, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hc0J j)
        _ = (Fintype.card J : ℝ) := by simp
    have h2 : H f * (∑ d ∈ E.laterDates, ∑ g, (u f).2.1 d g)
        ≤ ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum (fun g _ => ?_)
      have hsub : H f * (∑ d ∈ E.laterDates, (u f).2.1 d g)
          ≤ ∑ f', H f' * (∑ d ∈ E.laterDates, (u f').2.1 d g) :=
        Finset.single_le_sum (f := fun f' => H f' * ∑ d ∈ E.laterDates, (u f').2.1 d g)
          (fun f' _ => mul_nonneg (hH0 f')
            (Finset.sum_nonneg (fun d _ => (hu f').1.2.1 d g))) (Finset.mem_univ f)
      have hx0 : 0 ≤ ∑ i, x i (E.d₀, g) := Finset.sum_nonneg (fun i _ => ((hx i).1 (E.d₀, g)).1)
      linarith [hc0G g]
    have hscale : (∑ j, (u f).1 j) + ∑ d ∈ E.laterDates, ∑ g, (u f).2.1 d g = E.K f :=
      (hu f).1.2.2.2.2.1
    rw [← hscale, mul_add]; linarith
  have hBnd_y := hBnd y (fun j => (hy j).1)
  have hh_strict : ∀ i f, h i f + 1 ≤ Mh' := fun i f => by
    have h1 : h i f ≤ H f :=
      Finset.single_le_sum (f := fun k => h k f) (fun k _ => ((hx k).2.1 f).1) (Finset.mem_univ i)
    have h2 : H f ≤ ((Fintype.card J : ℝ)
        + ∑ g, ((∑ k, E.ω k (E.d₀, g)) + ∑ j, y j (E.d₀, g))) / E.K f :=
      (le_div_iff₀ (E.K_pos f)).2 (hHK f)
    linarith [hBnd_y.1 f]
  have hs_strict : ∀ i j, s i j + 1 ≤ 2 := fun i j => by
    have h1 : s i j ≤ ∑ k, s k j :=
      Finset.single_le_sum (f := fun k => s k j) (fun k _ => ((hx k).2.2.1 j).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ f, H f * (u f).1 j :=
      Finset.sum_nonneg (fun f _ => mul_nonneg (hH0 f) ((hu f).1.1 j))
    linarith [hc0J j]
  have hx_strict : ∀ i dg, x i dg + 1 ≤ M' := fun i dg => by
    obtain ⟨d, g⟩ := dg
    have h1 : x i (d, g) ≤ ∑ k, x k (d, g) :=
      Finset.single_le_sum (f := fun k => x k (d, g)) (fun k _ => ((hx k).1 (d, g)).1)
        (Finset.mem_univ i)
    have hF0 : 0 ≤ (Fintype.card F : ℝ) *
        ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
      have h0 : 0 ≤ H (Classical.arbitrary F) * E.K (Classical.arbitrary F) :=
        mul_nonneg (hH0 _) (E.K_pos _).le
      exact mul_nonneg (Nat.cast_nonneg _) (h0.trans (hHK _))
    by_cases hd : d = E.d₀
    · subst hd
      have hr0 : 0 ≤ ∑ f, H f * ∑ d' ∈ E.laterDates, (u f).2.1 d' g :=
        Finset.sum_nonneg (fun f _ => mul_nonneg (hH0 f)
          (Finset.sum_nonneg (fun d' _ => (hu f).1.2.1 d' g)))
      linarith [hc0G g, hBnd_y.2 (E.d₀, g)]
    · have hr_bnd : ∑ f, H f * (u f).2.1 d g
          ≤ (Fintype.card F : ℝ) *
            ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
        calc ∑ f, H f * (u f).2.1 d g
            ≤ ∑ f, H f * E.K f := Finset.sum_le_sum (fun f _ =>
              mul_le_mul_of_nonneg_left ((E.fundFeas_sub_box f pv (hu f).1).2.1 d g).2 (hH0 f))
          _ ≤ ∑ _ : F, ((Fintype.card J : ℝ)
                + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) :=
              Finset.sum_le_sum (fun f _ => hHK f)
          _ = (Fintype.card F : ℝ) *
                ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [hcD d hd g, hBnd_y.2 (d, g)]
  have hres_unit : ∀ f d, d ≠ E.d₀ → honP f d + falL f d ≤ val (blockD pv d) ((u f).2.1 d) := by
    intro f d hd
    have hrr := (hu f).1.2.2.2.2.2.2 d (E.mem_laterDates.2 hd)
    unfold OwnershipEconomy.resRes at hrr; rw [hret] at hrr
    have hβ0 := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).1
    have hLh0 : 0 ≤ val (blockD pv d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g))
    nlinarith
  have hdiv_nn : ∀ f d, d ≠ E.d₀ → 0 ≤ divF f d := fun f d hd =>
    add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg ((hu f).1.1 j) (hop_nn j d hd)))
      (by linarith [hres_unit f d hd])
  have hR_val : ∀ f d d', val (blockD pv d') (R f d) = H f * val (blockD pv d') ((u f).2.1 d) := by
    intro f d d'; unfold val R; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  refine ⟨(pv, x, h, s, y, u), hpv, ?_, ?_, ?_, ?_, ?_, ?_, hc0J, hcD⟩
  · intro j
    refine ⟨(hy j).1, (hy j).2, hval_nn j, hop_nn j, fun hcall => ?_⟩
    have hsum : ∑ d, vd p d (y j) = val p (y j) := sum_vd p (y j)
    refine ⟨?_, ret_ge_one _ hcall (by linarith [hval_nn j])⟩
    rw [return_equation _ hcall, hsum]
  · intro f
    refine ⟨(hu f), ?_⟩
    show ∑ i, q f * h i f = (∑ j, v j * (H f * (u f).1 j))
      + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d)
    rw [← Finset.mul_sum]
    change q f * H f = _
    unfold q; rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by ring)
    · exact Finset.sum_congr rfl (fun d _ => by rw [hR_val f d E.d₀]; ring)
  · intro f d hd
    rw [hR_val f d d]
    exact ⟨mul_le_mul_of_nonneg_left (hres_unit f d hd) (hH0 f), hdiv_nn f d hd⟩
  · intro f
    refine ⟨fun d hd => ⟨?_, ?_⟩, fun hBpos => ?_⟩
    · have hic := (hu f).1.2.2.2.2.2.1 d (E.mem_laterDates.2 hd)
      unfold OwnershipEconomy.icRes at hic; rw [hret] at hic
      unfold ClaimsIncentive.gain; nlinarith
    · rw [hR_val f d d]
      change H f * (honP f d + falL f d +
        ((∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)))
        = (∑ j, H f * (u f).1 j * vd p d (y j)) + H f * val (blockD pv d) ((u f).2.1 d)
      have h1 : honP f d + falL f d +
          ((∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d))
          = (∑ j, (u f).1 j * vd p d (y j)) + val (blockD pv d) ((u f).2.1 d) := by ring
      rw [h1, mul_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · refine ⟨?_, fun i => ?_⟩
      · rw [sub_mul, div_mul_cancel₀ _ hBpos.ne', one_mul]
      · have hBq : B f = q f * H f := by
          show ∑ k, q f * h k f = q f * ∑ k, h k f; rw [← Finset.mul_sum]
        have hqne : q f ≠ 0 := fun hq0 => by rw [hq0, zero_mul] at hBq; linarith
        have hHne : H f ≠ 0 := fun hH0' => by rw [hH0', mul_zero] at hBq; linarith
        show (H f * ∑ d ∈ E.laterDates, divF f d) / B f * (q f * h i f)
          = h i f * ∑ d ∈ E.laterDates, divF f d
        rw [hBq]; field_simp [hqne, hHne]
  · intro i
    refine ⟨fun dg => ((hx i).1 dg).1, fun f => ((hx i).2.1 f).1, fun j => ((hx i).2.2.1 j).1,
      (hx i).2.2.2.1, (hx i).2.2.2.2.1, fun x' h' s' hx'0 hh'0 hs'0 hb0 hbD => ?_, ?_, fun d hd => ?_⟩
    · by_contra hcon
      have hlt : E.U i (x i) < E.U i x' := lt_of_not_ge hcon
      have : Nonempty (D × G) := ⟨(E.d₀, Classical.arbitrary G)⟩
      obtain ⟨t1, ht10, ht11, ht1M⟩ := small_step M' (x i) x' (hx_strict i)
      obtain ⟨t2, ht20, ht21, ht2Mh⟩ := small_step Mh' (h i) h' (hh_strict i)
      obtain ⟨t3, ht30, ht31, ht3Ms⟩ := small_step 2 (s i) s' (hs_strict i)
      let t := min (min t1 t2) t3
      have ht0 : 0 < t := lt_min (lt_min ht10 ht20) ht30
      have ht1 : t < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt ht11
      have h1t : 0 ≤ 1 - t := by linarith
      have hx_bnd : ∀ dg, 0 ≤ ((1 - t) • x i + t • x') dg ∧ ((1 - t) • x i + t • x') dg ≤ M' := by
        intro dg; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg h1t ((hx i).1 dg).1) (mul_nonneg ht0.le (hx'0 dg)), ?_⟩
        by_cases hle : x' dg ≤ x i dg
        · linarith [hx_strict i dg, mul_le_mul_of_nonneg_left hle ht0.le]
        · push Not at hle
          have hmt : t ≤ t1 := (min_le_left _ _).trans (min_le_left _ _)
          nlinarith [ht1M dg]
      have hh_bnd : ∀ f, 0 ≤ ((1 - t) • h i + t • h') f ∧ ((1 - t) • h i + t • h') f ≤ Mh' := by
        intro f; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg h1t ((hx i).2.1 f).1) (mul_nonneg ht0.le (hh'0 f)), ?_⟩
        by_cases hle : h' f ≤ h i f
        · linarith [hh_strict i f, mul_le_mul_of_nonneg_left hle ht0.le]
        · push Not at hle
          have hmt : t ≤ t2 := (min_le_left _ _).trans (min_le_right _ _)
          nlinarith [ht2Mh f]
      have hs_bnd : ∀ j, 0 ≤ ((1 - t) • s i + t • s') j ∧ ((1 - t) • s i + t • s') j ≤ 2 := by
        intro j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg h1t ((hx i).2.2.1 j).1) (mul_nonneg ht0.le (hs'0 j)), ?_⟩
        by_cases hle : s' j ≤ s i j
        · linarith [hs_strict i j, mul_le_mul_of_nonneg_left hle ht0.le]
        · push Not at hle
          have hmt : t ≤ t3 := min_le_right _ _
          nlinarith [ht3Ms j]
      have hcomb0 : vd p E.d₀ ((1 - t) • x i + t • x')
            + (∑ f, q f * ((1 - t) • h i + t • h') f)
            + (∑ j, v j * ((1 - t) • s i + t • s') j)
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        rw [vd_lin]
        have hsf : ∑ f, q f * ((1 - t) • h i + t • h') f
            = (1 - t) * (∑ f, q f * h i f) + t * (∑ f, q f * h' f) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun f _ => by ring)
        have hssj : ∑ j, v j * ((1 - t) • s i + t • s') j
            = (1 - t) * (∑ j, v j * s i j) + t * (∑ j, v j * s' j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsf, hssj]
        have h1 := mul_le_mul_of_nonneg_left (hx i).2.2.2.1 h1t
        have h2 := mul_le_mul_of_nonneg_left hb0 ht0.le
        linarith
      have hcombD : ∀ d, d ≠ E.d₀ → vd p d ((1 - t) • x i + t • x')
          ≤ vd p d (E.ω i) + (∑ j, ((1 - t) • s i + t • s') j * vd p d (y j)) +
            ∑ f, (H f * E.γ i f d * honP f d + ((1 - t) • h i + t • h') f * divF f d) := by
        intro d hd
        rw [vd_lin]
        have hssj : ∑ j, ((1 - t) • s i + t • s') j * vd p d (y j)
            = (1 - t) * (∑ j, s i j * vd p d (y j)) + t * (∑ j, s' j * vd p d (y j)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        have hsf : ∑ f, (H f * E.γ i f d * honP f d + ((1 - t) • h i + t • h') f * divF f d)
            = (1 - t) * (∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))
              + t * (∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun f _ => by ring)
        rw [hssj, hsf]
        have h1 := mul_le_mul_of_nonneg_left ((hx i).2.2.2.2.1 d hd) h1t
        have h2 := mul_le_mul_of_nonneg_left (hbD d hd) ht0.le
        linarith
      have hz := (hx i).2.2.2.2.2 ((1 - t) • x i + t • x') ((1 - t) • h i + t • h')
        ((1 - t) • s i + t • s') hx_bnd hh_bnd hs_bnd hcomb0 hcombD
      exact absurd hz (not_le.2 (hss i (x i) x' hlt t ht0 ht1))
    · have hpos := E.W0_pos i pv y
      unfold OwnershipEconomy.W0 at hpos; rw [hret] at hpos
      have hcl : ∀ j, E.cl₀ j (y j) = block (y j) E.d₀ := fun j => E.cl₀_eq j (y j) (hy j).1
      have heq : val (blockD pv E.d₀) (block (E.ω i) E.d₀)
            + ∑ j, E.θ₀ i j * (ve pv j + val (blockD pv E.d₀) (E.cl₀ j (y j)))
          = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        have h1 : val (blockD pv E.d₀) (block (E.ω i) E.d₀) = vd p E.d₀ (E.ω i) := rfl
        rw [h1]; congr 1
        exact Finset.sum_congr rfl (fun j _ => by rw [hcl j]; rfl)
      linarith
    · have h1 : 0 < vd p d (E.ω i) :=
        val_pos (blockD pv d) (hpv.2 d hd) (block (E.ω i) d) (fun g => E.ω_pos i (d, g))
      have h2 : 0 ≤ ∑ j, s i j * vd p d (y j) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg ((hx i).2.2.1 j).1 (hop_nn j d hd))
      have h3 : 0 ≤ ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d) :=
        Finset.sum_nonneg (fun f _ => by
          have hhp : 0 ≤ honP f d := by
            have hb := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).2
            exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun g _ =>
              mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g)))
          exact add_nonneg (mul_nonneg (mul_nonneg (hH0 f) (E.γ_nonneg i f d)) hhp)
            (mul_nonneg ((hx i).2.1 f).1 (hdiv_nn f d hd)))
      linarith
  · intro g
    have h1 := hc0G g
    have heq : ∑ f, H f * ∑ d ∈ E.laterDates, (u f).2.1 d g
        = ∑ f, ∑ d ∈ E.laterDates, R f d g :=
      Finset.sum_congr rfl (fun f _ => Finset.mul_sum E.laterDates (fun d => (u f).2.1 d g) (H f))
    linarith

/-! ### Part 2: Individual rationality and exact clearing under strict monotonicity -/

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Individual rationality:** every household weakly prefers its liquid ownership equilibrium
consumption to any non-negative autarkic consumption plan financed by retaining its initial
endowment `ω i` and founding shares `θ₀ i` (`h' = 0`, `s' = θ₀ i`). -/
theorem liquid_individually_rational (E : OwnershipEconomy I J F D G)
    {z : LiqEqTuple I J F D G} (hz : IsLiquidEq E z) (i : I)
    (x' : D × G → ℝ) (hx'0 : ∀ dg, 0 ≤ x' dg)
    (hbud : ∀ d, vd (pg z.1) d x' ≤ vd (pg z.1) d (E.ω i) + ∑ j, E.θ₀ i j * vd (pg z.1) d (z.2.2.2.2.1 j)) :
    E.U i x' ≤ E.U i (z.2.1 i) := by
  have hopt := (hz.2.2.2.2.2.1 i).2.2.2.2.2.1 x' 0 (E.θ₀ i) hx'0 (fun _ => le_rfl)
    (fun j => (E.θ₀_pos i j).le)
  refine hopt ?_ ?_
  · have hb0 := hbud E.d₀
    have hsum : ∑ j, E.θ₀ i j * (ve z.1 j + vd (pg z.1) E.d₀ (z.2.2.2.2.1 j))
        = (∑ j, ve z.1 j * E.θ₀ i j) + ∑ j, E.θ₀ i j * vd (pg z.1) E.d₀ (z.2.2.2.2.1 j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h0 : ∑ f, (((∑ j, ve z.1 j * (z.2.2.2.2.2 f).1 j) +
        ∑ d ∈ E.laterDates, val (blockD z.1 E.d₀) ((z.2.2.2.2.2 f).2.1 d)) * (0 : F → ℝ) f) = 0 := by
      simp
    linarith
  · intro d hd
    have hbd := hbud d
    have hH0 : ∀ f, 0 ≤ ∑ k, z.2.2.1 k f := fun f =>
      Finset.sum_nonneg (fun k _ => (hz.2.2.2.2.2.1 k).2.1 f)
    have hhon0 : ∀ f, 0 ≤ (1 - E.βe f (z.2.2.2.2.2 f).2.2) * val (blockD z.1 d) (E.Lhon f d) := by
      intro f
      have hb := (E.βe_bounds f (z.2.2.2.2.2 f).2.2 (hz.2.2.1 f).1.1.2.2.2.1).2
      exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun g _ =>
        mul_nonneg ((hz.1.2 d hd).1 g) (E.Lhon_nonneg f d g)))
    have hcl0 : 0 ≤ ∑ f, ((∑ k, z.2.2.1 k f) * E.γ i f d *
        ((1 - E.βe f (z.2.2.2.2.2 f).2.2) * val (blockD z.1 d) (E.Lhon f d))
        + (0 : F → ℝ) f * ((∑ j, (z.2.2.2.2.2 f).1 j * vd (pg z.1) d (z.2.2.2.2.1 j))
          + (val (blockD z.1 d) ((z.2.2.2.2.2 f).2.1 d)
            - (1 - E.βe f (z.2.2.2.2.2 f).2.2) * val (blockD z.1 d) (E.Lhon f d)
            - E.αe f (z.2.2.2.2.2 f).2.2 * val (blockD z.1 d) (E.Lfal f d)))) := by
      refine Finset.sum_nonneg (fun f _ => ?_)
      simp only [Pi.zero_apply, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (hH0 f) (E.γ_nonneg i f d)) (hhon0 f)
    linarith

omit [Nonempty J] [Nonempty F] [DecidableEq J] in
/-- **Exact clearing under strictly monotone preferences** in a liquid integrated ownership
equilibrium: every goods price is strictly positive, every household exhausts every date budget,
date-`d₀` goods clear with exact equality, enterprise ownership obeys complementary slackness
`v j * (1 − ∑ i, s i j − ∑ f, A f j) = 0`, and later-date goods clear with exact equality when
ownership clears and false-claim leakage is zero. -/
theorem liquid_strict_monotone_clearing (E : OwnershipEconomy I J F D G)
    (hmono : ∀ (i : I) (x : D × G → ℝ) (s : D × G) (ε : ℝ), 0 < ε →
      E.U i x < E.U i (x + Pi.single s ε))
    {z : LiqEqTuple I J F D G} (hz : IsLiquidEq E z) :
    let pv := z.1; let x := z.2.1; let h := z.2.2.1; let s := z.2.2.2.1
    let y := z.2.2.2.2.1; let u := z.2.2.2.2.2
    let p := pg pv; let v := ve pv
    let H : F → ℝ := fun f => ∑ i, h i f
    let q : F → ℝ := fun f =>
      (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
    let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
    let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
    let divF : F → D → ℝ := fun f d =>
      (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
    (∀ dg, 0 < p dg) ∧
    (∀ i, vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
        = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) ∧
      ∀ d, d ≠ E.d₀ → vd p d (x i) = vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
        + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
    (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
    (∀ j, v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j)) = 0) ∧
    ((∀ j, (∑ i, s i j) + ∑ f, H f * (u f).1 j = 1) →
      (∀ f d, d ≠ E.d₀ → falL f d = 0) →
      ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        = (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, H f * (u f).2.1 d g) := by
  intro pv x h s y u p v H q honP falL divF
  have hpv := hz.1
  have hx := hz.2.2.2.2.2.1
  have hc0G := hz.2.2.2.2.2.2.1
  have hc0J := hz.2.2.2.2.2.2.2.1
  have hcD := hz.2.2.2.2.2.2.2.2
  have hsingle_vd : ∀ (d d' : D) (g : G) (ε : ℝ) (z0 : D × G → ℝ),
      vd p d' (z0 + Pi.single (d, g) ε) = vd p d' z0 + (if d' = d then p (d, g) * ε else 0) := by
    intro d d' g ε z0
    unfold vd; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
    by_cases hdd : d' = d
    · subst hdd; simp only [ite_true]
      have hs1 : ∀ g' : G, p (d', g') * (Pi.single (M := fun _ : D × G => ℝ) (d', g) ε (d', g'))
          = if g' = g then p (d', g) * ε else 0 := by
        intro g'; by_cases hg : g' = g
        · subst hg; simp
        · simp [hg]
      rw [Finset.sum_congr rfl (fun g' _ => hs1 g')]; simp
    · simp only [hdd, ite_false]
      refine Finset.sum_eq_zero (fun g' _ => ?_)
      have hne : (d', g') ≠ (d, g) := fun h0 => hdd (Prod.mk.inj h0).1
      simp [Pi.single_eq_of_ne hne]
  have hp_pos : ∀ dg, 0 < p dg := by
    intro ⟨d, g⟩
    have hnn : 0 ≤ p (d, g) := (PFin_nonneg hpv).1 (d, g)
    by_contra hle
    have hp0 : p (d, g) = 0 := le_antisymm (not_lt.1 hle) hnn
    let i0 : I := Classical.arbitrary I
    let x' : D × G → ℝ := x i0 + Pi.single (d, g) 1
    have hx'0 : ∀ dg', 0 ≤ x' dg' := fun dg' => by
      simp only [x', Pi.add_apply]
      by_cases h1 : dg' = (d, g)
      · subst h1; simp; linarith [(hx i0).1 (d, g)]
      · simp only [Pi.single_eq_of_ne h1, add_zero]; exact (hx i0).1 dg'
    have hb0 : vd p E.d₀ x' + (∑ f, q f * h i0 f) + (∑ j, v j * s i0 j)
        ≤ vd p E.d₀ (E.ω i0) + ∑ j, E.θ₀ i0 j * (v j + vd p E.d₀ (y j)) := by
      have hv := hsingle_vd d E.d₀ g 1 (x i0)
      rw [hp0, zero_mul, ite_self, add_zero] at hv
      have h0 := (hx i0).2.2.2.1; linarith
    have hbD : ∀ d', d' ≠ E.d₀ → vd p d' x'
        ≤ vd p d' (E.ω i0) + (∑ j, s i0 j * vd p d' (y j))
          + ∑ f, (H f * E.γ i0 f d' * honP f d' + h i0 f * divF f d') := by
      intro d' hd'
      have hv := hsingle_vd d d' g 1 (x i0)
      rw [hp0, zero_mul, ite_self, add_zero] at hv
      have h0 := (hx i0).2.2.2.2.1 d' hd'; linarith
    have hopt := (hx i0).2.2.2.2.2.1 x' (h i0) (s i0) hx'0 (hx i0).2.1 (hx i0).2.2.1 hb0 hbD
    exact absurd hopt (not_le.2 (hmono i0 (x i0) (d, g) 1 one_pos))
  have hbind : ∀ i, (vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
        = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
      ∀ d, d ≠ E.d₀ → vd p d (x i) = vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
        + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d) := by
    intro i
    have hbud_eq : ∀ d, (if d = E.d₀ then vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
          else vd p d (x i))
        = (if d = E.d₀ then vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
          else vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
            + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) := by
      intro d
      by_contra hne
      have hle : (if d = E.d₀ then vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
            else vd p d (x i))
          ≤ (if d = E.d₀ then vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
            else vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
              + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) := by
        split_ifs with hd
        · exact (hx i).2.2.2.1
        · exact (hx i).2.2.2.2.1 d hd
      have hlt := lt_of_le_of_ne hle hne
      let g0 : G := Classical.arbitrary G
      let slack := (if d = E.d₀ then vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
            else vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
              + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))
          - (if d = E.d₀ then vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j)
            else vd p d (x i))
      have hslack : 0 < slack := sub_pos.2 hlt
      let ε := slack / p (d, g0)
      have hε : 0 < ε := div_pos hslack (hp_pos (d, g0))
      let x' : D × G → ℝ := x i + Pi.single (d, g0) ε
      have hx'0 : ∀ dg', 0 ≤ x' dg' := fun dg' => by
        simp only [x', Pi.add_apply]
        by_cases h1 : dg' = (d, g0)
        · subst h1; simp; linarith [(hx i).1 (d, g0)]
        · simp only [Pi.single_eq_of_ne h1, add_zero]; exact (hx i).1 dg'
      have hpε : p (d, g0) * ε = slack := mul_div_cancel₀ slack (hp_pos (d, g0)).ne'
      have hb0 : vd p E.d₀ x' + (∑ f, q f * h i f) + (∑ j, v j * s i j)
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        have hv := hsingle_vd d E.d₀ g0 ε (x i)
        by_cases hd : E.d₀ = d
        · subst hd
          simp only [ite_true] at hv
          dsimp only [slack] at hpε; simp only [ite_true] at hpε
          dsimp only [x']; linarith
        · simp only [hd, ite_false, add_zero] at hv; dsimp only [x']; linarith [(hx i).2.2.2.1]
      have hbD : ∀ d', d' ≠ E.d₀ → vd p d' x'
          ≤ vd p d' (E.ω i) + (∑ j, s i j * vd p d' (y j))
            + ∑ f, (H f * E.γ i f d' * honP f d' + h i f * divF f d') := by
        intro d' hd'
        have hv := hsingle_vd d d' g0 ε (x i)
        by_cases heq : d' = d
        · subst heq
          simp only [ite_true] at hv
          dsimp only [slack] at hpε; simp only [hd', ite_false] at hpε
          dsimp only [x']; linarith
        · simp only [heq, ite_false, add_zero] at hv; dsimp only [x']; linarith [(hx i).2.2.2.2.1 d' hd']
      have hopt := (hx i).2.2.2.2.2.1 x' (h i) (s i) hx'0 (hx i).2.1 (hx i).2.2.1 hb0 hbD
      exact absurd hopt (not_le.2 (hmono i (x i) (d, g0) ε hε))
    exact ⟨by simpa using hbud_eq E.d₀, fun d hd => by simpa [hd] using hbud_eq d⟩
  -- Date-d₀ sum of binding budgets → exact date-d₀ goods clearing + ownership complementary slackness
  have hsum0 : (∑ g, p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
        - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)))
      + ∑ j, v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j)) = 0 := by
    have hsb : ∑ i, (vd p E.d₀ (x i) + (∑ f, q f * h i f) + (∑ j, v j * s i j))
        = ∑ i, (vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) :=
      Finset.sum_congr rfl (fun i _ => (hbind i).1)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsb
    have hθ : ∑ i, ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) = (∑ j, v j) + ∑ j, vd p E.d₀ (y j) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j, ∑ i, E.θ₀ i j * (v j + vd p E.d₀ (y j)) = v j + vd p E.d₀ (y j) := fun j => by
        rw [← Finset.sum_mul, E.θ₀_sum j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    have hvs : ∑ i, ∑ j, v j * s i j = ∑ j, v j * ∑ i, s i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    have hfh : ∑ i, ∑ f, q f * h i f
        = (∑ j, v j * ∑ f, H f * (u f).1 j)
          + ∑ g, p (E.d₀, g) * ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g := by
      rw [Finset.sum_comm]
      have h1 : ∀ f, ∑ i, q f * h i f = q f * H f := fun f => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl (fun f _ => h1 f)]
      have h2 : ∀ f, q f * H f = (∑ j, v j * (H f * (u f).1 j))
          + ∑ g, p (E.d₀, g) * ∑ d ∈ E.laterDates, H f * (u f).2.1 d g := fun f => by
        unfold q; rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl (fun j _ => by ring)
        · unfold val blockD
          have h3 : ∀ d ∈ E.laterDates, (∑ g, pv (Sum.inl (E.d₀, g)) * (u f).2.1 d g) * H f
              = ∑ g, p (E.d₀, g) * (H f * (u f).2.1 d g) := fun d _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun g _ => by simp [p, pg]; ring)
          rw [Finset.sum_congr rfl h3, Finset.sum_comm]
          exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
      rw [Finset.sum_congr rfl (fun f _ => h2 f), Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm))
    have hgx : ∑ i, vd p E.d₀ (x i) = ∑ g, p (E.d₀, g) * ∑ i, x i (E.d₀, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgω : ∑ i, vd p E.d₀ (E.ω i) = ∑ g, p (E.d₀, g) * ∑ i, E.ω i (E.d₀, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgy : ∑ j, vd p E.d₀ (y j) = ∑ g, p (E.d₀, g) * ∑ j, y j (E.d₀, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have htermG : ∑ g, p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
          - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g))
        = (∑ g, p (E.d₀, g) * ∑ i, E.ω i (E.d₀, g)) + (∑ g, p (E.d₀, g) * ∑ j, y j (E.d₀, g))
          - (∑ g, p (E.d₀, g) * ∑ i, x i (E.d₀, g))
          - ∑ g, p (E.d₀, g) * ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    have htermJ : ∑ j, v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j))
        = (∑ j, v j) - (∑ j, v j * ∑ i, s i j) - ∑ j, v j * ∑ f, H f * (u f).1 j := by
      simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    linarith
  have hnnG : ∀ g, 0 ≤ p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
      - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)) := fun g =>
    mul_nonneg (hp_pos (E.d₀, g)).le (by linarith [hc0G g])
  have hnnJ : ∀ j, 0 ≤ v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j)) := fun j =>
    mul_nonneg ((PFin_nonneg hpv).2 j) (by linarith [hc0J j])
  have hsG0 : ∑ g, p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
      - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)) = 0 := by
    have h1 := Finset.sum_nonneg (s := Finset.univ) (fun g _ => hnnG g)
    have h2 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hnnJ j)
    linarith
  have hsJ0 : ∑ j, v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j)) = 0 := by linarith
  have hex0 : ∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g) := by
    intro g
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hnnG g')).1 hsG0 g (Finset.mem_univ g)
    have hdiff := (mul_eq_zero.1 hz0).resolve_left (hp_pos (E.d₀, g)).ne'
    linarith
  have hcompJ : ∀ j, v j * (1 - ((∑ i, s i j) + ∑ f, H f * (u f).1 j)) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hnnJ j')).1 hsJ0 j (Finset.mem_univ j)
  refine ⟨hp_pos, hbind, hex0, hcompJ, fun hA1 hfl0 d hd => ?_⟩
  have hsbD : ∑ i, vd p d (x i)
      = ∑ i, (vd p d (E.ω i) + (∑ j, s i j * vd p d (y j))
        + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) :=
    Finset.sum_congr rfl (fun i _ => (hbind i).2 d hd)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsbD
  have hownD : (∑ i, ∑ j, s i j * vd p d (y j))
      + (∑ i, ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))
      = (∑ j, vd p d (y j)) + ∑ f, H f * val (blockD pv d) ((u f).2.1 d) := by
    have hs1 : ∑ i, ∑ j, s i j * vd p d (y j) = ∑ j, (∑ i, s i j) * vd p d (y j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    have hf1 : ∑ i, ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)
        = (∑ j, (∑ f, H f * (u f).1 j) * vd p d (y j))
          + ∑ f, H f * val (blockD pv d) ((u f).2.1 d) := by
      rw [Finset.sum_comm]
      have hpf : ∀ f, ∑ i, (H f * E.γ i f d * honP f d + h i f * divF f d)
          = (∑ j, (H f * (u f).1 j) * vd p d (y j)) + H f * val (blockD pv d) ((u f).2.1 d) := by
        intro f; rw [Finset.sum_add_distrib]
        have hγ : ∑ i, H f * E.γ i f d * honP f d = H f * honP f d := by
          have hr : ∀ i, H f * E.γ i f d * honP f d = E.γ i f d * (H f * honP f d) := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => hr i), ← Finset.sum_mul, E.γ_sum f d, one_mul]
        rw [hγ, ← Finset.sum_mul]
        have hfl := hfl0 f d hd
        change H f * honP f d + H f * ((∑ j, (u f).1 j * vd p d (y j))
            + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)) = _
        rw [hfl, sub_zero]
        have hsimp : H f * honP f d + H f * ((∑ j, (u f).1 j * vd p d (y j))
            + (val (blockD pv d) ((u f).2.1 d) - honP f d))
            = H f * (∑ j, (u f).1 j * vd p d (y j)) + H f * val (blockD pv d) ((u f).2.1 d) := by ring
        rw [hsimp, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [Finset.sum_congr rfl (fun f _ => hpf f), Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    rw [hs1, hf1, ← add_assoc, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← add_mul, hA1 j, one_mul]
  have hsumD : ∑ g, p (d, g) * (((∑ i, E.ω i (d, g)) + (∑ j, y j (d, g))
      + ∑ f, H f * (u f).2.1 d g) - ∑ i, x i (d, g)) = 0 := by
    have hgx : ∑ i, vd p d (x i) = ∑ g, p (d, g) * ∑ i, x i (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgω : ∑ i, vd p d (E.ω i) = ∑ g, p (d, g) * ∑ i, E.ω i (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgy : ∑ j, vd p d (y j) = ∑ g, p (d, g) * ∑ j, y j (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgr : ∑ f, H f * val (blockD pv d) ((u f).2.1 d)
        = ∑ g, p (d, g) * ∑ f, H f * (u f).2.1 d g := by
      unfold val blockD
      have hr1 : ∀ f, H f * ∑ g, pv (Sum.inl (d, g)) * (u f).2.1 d g
          = ∑ g, p (d, g) * (H f * (u f).2.1 d g) := fun f => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by simp [p, pg]; ring)
      rw [Finset.sum_congr rfl (fun f _ => hr1 f), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hnnD : ∀ g, 0 ≤ p (d, g) * (((∑ i, E.ω i (d, g)) + (∑ j, y j (d, g))
      + ∑ f, H f * (u f).2.1 d g) - ∑ i, x i (d, g)) := fun g =>
    mul_nonneg (hp_pos (d, g)).le (by linarith [hcD d hd g])
  intro g
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hnnD g')).1 hsumD g (Finset.mem_univ g)
  have hdiff := (mul_eq_zero.1 hz0).resolve_left (hp_pos (d, g)).ne'
  linarith

/-! ### Part 3: First Welfare Theorem from pure ownership liquidity -/

private lemma exists_small_pos_step {J : Type*} (spanJ : Finset J) (s Δ : J → ℝ)
    (hs : ∀ j ∈ spanJ, 0 < s j) (hsupp : ∀ j, j ∉ spanJ → Δ j = 0) (hs0 : ∀ j, 0 ≤ s j) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ j, 0 ≤ s j + t * Δ j := by
  by_cases hne : spanJ.Nonempty
  · let M : ℝ := 1 + ∑ j ∈ spanJ, |Δ j|
    let m : ℝ := spanJ.inf' hne s
    have hM : 0 < M := by
      have : 0 ≤ ∑ j ∈ spanJ, |Δ j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      linarith
    have hm : 0 < m := (Finset.lt_inf'_iff hne).2 hs
    let t : ℝ := min (1 / 2) (m / M)
    refine ⟨t, lt_min (by norm_num) (div_pos hm hM), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    intro j
    by_cases hj : j ∈ spanJ
    · have hm_le : m ≤ s j := Finset.inf'_le s hj
      have hΔ_le : |Δ j| ≤ M := by
        have h1 : |Δ j| ≤ ∑ k ∈ spanJ, |Δ k| :=
          Finset.single_le_sum (f := fun k => |Δ k|) (fun _ _ => abs_nonneg _) hj
        linarith
      have ht_le : t ≤ m / M := min_le_right _ _
      have hprod : t * |Δ j| ≤ m := by
        calc t * |Δ j| ≤ (m / M) * M := mul_le_mul ht_le hΔ_le (abs_nonneg _) (div_pos hm hM).le
          _ = m := div_mul_cancel₀ m hM.ne'
      have hneg : -|Δ j| ≤ Δ j := neg_abs_le (Δ j)
      have hmul : -(t * |Δ j|) ≤ t * Δ j := by
        have ht0 : 0 ≤ t := (lt_min (by norm_num) (div_pos hm hM)).le
        nlinarith
      linarith
    · rw [hsupp j hj, mul_zero, add_zero]; exact hs0 j
  · refine ⟨1 / 2, by norm_num, by norm_num, fun j => ?_⟩
    have hj : j ∉ spanJ := fun h => hne ⟨j, h⟩
    rw [hsupp j hj, mul_zero, add_zero]; exact hs0 j

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **First Welfare Theorem from pure ownership liquidity:** if a liquid integrated ownership
equilibrium admits positive date weights `lw` (`lw d₀ = 1`) pricing a spanning set `spanJ` of
enterprises (`v j = ∑_{d ≠ d₀} lw d * vd p d (y j)`) on which every household holds strictly
interior ownership (`0 < s i j`), and enterprises maximise `lw`-weighted value while physical
markets clear with equality (holding equilibrium reserve storage fixed), then the allocation is
**globally Pareto efficient** — without introducing debt, borrowing, or short selling. -/
theorem liquid_ownership_pareto_efficient (E : OwnershipEconomy I J F D G)
    {z : LiqEqTuple I J F D G} (hz : IsLiquidEq E z)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hlns : ∀ (i : I) (x : D × G → ℝ), (∀ dg, 0 ≤ x dg) →
      ∀ (p' : D × G → ℝ) (ε : ℝ), 0 < ε →
        ∃ x' : D × G → ℝ, (∀ dg, 0 ≤ x' dg) ∧
          val p' x' < val p' x + ε ∧ E.U i x < E.U i x')
    (lw : D → ℝ) (hlw0 : lw E.d₀ = 1) (hlwpos : ∀ d, 0 < lw d)
    (spanJ : Finset J)
    (hval_span : ∀ j ∈ spanJ, ve z.1 j = ∑ d ∈ E.laterDates, lw d * vd (pg z.1) d (z.2.2.2.2.1 j))
    (hspan : ∀ d ∈ E.laterDates, ∃ w : J → ℝ, (∀ j, j ∉ spanJ → w j = 0) ∧
      ∀ d' ∈ E.laterDates, ∑ j ∈ spanJ, w j * vd (pg z.1) d' (z.2.2.2.2.1 j) = if d' = d then 1 else 0)
    (hint : ∀ i, ∀ j ∈ spanJ, 0 < z.2.2.2.1 i j)
    (hy_lwopt : ∀ j, ∀ y' ∈ E.Y j,
      ∑ d, lw d * vd (pg z.1) d y' ≤ ∑ d, lw d * vd (pg z.1) d (z.2.2.2.2.1 j))
    (hclr0 : ∀ g, (∑ i, z.2.1 i (E.d₀, g))
        + (∑ f, ∑ d ∈ E.laterDates, (∑ i, z.2.2.1 i f) * (z.2.2.2.2.2 f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, z.2.2.2.2.1 j (E.d₀, g))
    (hclrD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, z.2.1 i (d, g)
      = (∑ i, E.ω i (d, g)) + (∑ j, z.2.2.2.2.1 j (d, g))
        + ∑ f, (∑ i, z.2.2.1 i f) * (z.2.2.2.2.2 f).2.1 d g)
    (x' : I → D × G → ℝ) (y' : J → D × G → ℝ)
    (hy' : ∀ j, y' j ∈ E.Y j) (hx'0 : ∀ i dg, 0 ≤ x' i dg)
    (hfeas0 : ∀ g, (∑ i, x' i (E.d₀, g))
        + (∑ f, ∑ d ∈ E.laterDates, (∑ i, z.2.2.1 i f) * (z.2.2.2.2.2 f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y' j (E.d₀, g))
    (hfeasD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x' i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y' j (d, g))
        + ∑ f, (∑ i, z.2.2.1 i f) * (z.2.2.2.2.2 f).2.1 d g)
    (hweak : ∀ i, E.U i (z.2.1 i) ≤ E.U i (x' i)) :
    ∀ i, ¬ E.U i (z.2.1 i) < E.U i (x' i) := by
  set pv := z.1; set x := z.2.1; set h := z.2.2.1; set s := z.2.2.2.1
  set y := z.2.2.2.2.1; set u := z.2.2.2.2.2
  set p := pg pv; set v := ve pv
  let pHat : D × G → ℝ := fun dg => lw dg.1 * p dg
  have hval_pHat : ∀ a : D × G → ℝ, val pHat a = ∑ d, lw d * vd p d a := fun a => by
    unfold val vd pHat
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  have hsum_split : ∀ f : D → ℝ, ∑ d, f d = f E.d₀ + ∑ d ∈ E.laterDates, f d := fun f => by
    have h1 : E.laterDates = Finset.univ.erase E.d₀ := by
      ext d; simp [OwnershipEconomy.laterDates]
    rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ E.d₀)]
  choose w hw_supp hw_span using hspan
  -- Key step: interior spanning ownership collapses date budgets to a single intertemporal budget
  have hstrict_cost : ∀ (i : I) (xb : D × G → ℝ), (∀ dg, 0 ≤ xb dg) →
      E.U i (x i) < E.U i xb → val pHat (x i) < val pHat xb := by
    intro i xb hxb0 hlt
    by_contra hle
    have hcost : ∑ d, lw d * vd p d xb ≤ ∑ d, lw d * vd p d (x i) := by
      rw [← hval_pHat, ← hval_pHat]; exact not_lt.1 hle
    let Δs : J → ℝ := fun j =>
      ∑ d ∈ E.laterDates.attach, (vd p d.1 xb - vd p d.1 (x i)) * w d.1 d.2 j
    have hΔ_supp : ∀ j, j ∉ spanJ → Δs j = 0 := fun j hj =>
      Finset.sum_eq_zero (fun d _ => by rw [hw_supp d.1 d.2 j hj, mul_zero])
    have hΔ_div : ∀ d ∈ E.laterDates,
        ∑ j, Δs j * vd p d (y j) = vd p d xb - vd p d (x i) := by
      intro d hd
      have h1 : ∑ j, Δs j * vd p d (y j) = ∑ j ∈ spanJ, Δs j * vd p d (y j) := by
        symm; refine Finset.sum_subset (Finset.subset_univ spanJ) (fun j _ hj => ?_)
        rw [hΔ_supp j hj, zero_mul]
      rw [h1]
      simp only [Δs, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h2 : ∀ d' ∈ E.laterDates.attach,
          ∑ j ∈ spanJ, (vd p d'.1 xb - vd p d'.1 (x i)) * w d'.1 d'.2 j * vd p d (y j)
          = (vd p d'.1 xb - vd p d'.1 (x i)) * (if d = d'.1 then 1 else 0) := by
        intro d' _
        rw [← hw_span d'.1 d'.2 d hd, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [Finset.sum_congr rfl h2]
      have h3 : ∑ d' ∈ E.laterDates.attach,
            (vd p d'.1 xb - vd p d'.1 (x i)) * (if d = d'.1 then 1 else 0)
          = ∑ d' ∈ E.laterDates.attach,
            if d' = ⟨d, hd⟩ then vd p d xb - vd p d (x i) else 0 := by
        refine Finset.sum_congr rfl (fun d' _ => ?_)
        by_cases hdd : d' = ⟨d, hd⟩
        · subst hdd; simp
        · have hne : d ≠ d'.1 := fun h0 => hdd (Subtype.ext h0.symm)
          simp [hdd, hne]
      rw [h3, Finset.sum_ite_eq']
      simp
    have hΔ_val : ∑ j, v j * Δs j = ∑ d ∈ E.laterDates, lw d * (vd p d xb - vd p d (x i)) := by
      have h1 : ∑ j, v j * Δs j = ∑ j ∈ spanJ, v j * Δs j := by
        symm; refine Finset.sum_subset (Finset.subset_univ spanJ) (fun j _ hj => ?_)
        rw [hΔ_supp j hj, mul_zero]
      rw [h1]
      have h2 : ∑ j ∈ spanJ, v j * Δs j
          = ∑ j ∈ spanJ, ∑ d ∈ E.laterDates, lw d * (Δs j * vd p d (y j)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [hval_span j hj, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun d _ => by ring)
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [← Finset.mul_sum]
      have h3 : ∑ j ∈ spanJ, Δs j * vd p d (y j) = ∑ j, Δs j * vd p d (y j) := by
        refine Finset.sum_subset (Finset.subset_univ spanJ) (fun j _ hj => ?_)
        rw [hΔ_supp j hj, zero_mul]
      rw [h3, hΔ_div d hd]
    obtain ⟨t, ht0, ht1, hs_nn⟩ :=
      exists_small_pos_step spanJ (s i) Δs (hint i) hΔ_supp (hz.2.2.2.2.2.1 i).2.2.1
    let xt : D × G → ℝ := (1 - t) • x i + t • xb
    let st : J → ℝ := fun j => s i j + t * Δs j
    have hxt0 : ∀ dg, 0 ≤ xt dg := fun dg => by
      simp only [xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) ((hz.2.2.2.2.2.1 i).1 dg)) (mul_nonneg ht0.le (hxb0 dg))
    have hbud0 : vd p E.d₀ xt
          + (∑ f, ((∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f)
          + (∑ j, v j * st j)
        ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
      have hvd : vd p E.d₀ xt = vd p E.d₀ (x i) + t * (vd p E.d₀ xb - vd p E.d₀ (x i)) := by
        rw [vd_lin]; ring
      have hvs : ∑ j, v j * st j = (∑ j, v j * s i j) + t * ∑ j, v j * Δs j := by
        simp only [st, mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      have hdiff_le : (vd p E.d₀ xb - vd p E.d₀ (x i))
          + ∑ d ∈ E.laterDates, lw d * (vd p d xb - vd p d (x i)) ≤ 0 := by
        have h1 := hsum_split (fun d => lw d * vd p d xb)
        have h2 := hsum_split (fun d => lw d * vd p d (x i))
        rw [hlw0, one_mul] at h1 h2
        have h3 : ∑ d ∈ E.laterDates, lw d * (vd p d xb - vd p d (x i))
            = (∑ d ∈ E.laterDates, lw d * vd p d xb) - ∑ d ∈ E.laterDates, lw d * vd p d (x i) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      have horig := (hz.2.2.2.2.2.1 i).2.2.2.1
      rw [hvd, hvs, hΔ_val]
      nlinarith
    have hbudD : ∀ d, d ≠ E.d₀ → vd p d xt
        ≤ vd p d (E.ω i) + (∑ j, st j * vd p d (y j))
          + ∑ f, ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            + h i f * ((∑ j, (u f).1 j * vd p d (y j))
              + (val (blockD pv d) ((u f).2.1 d)
                - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)))) := by
      intro d hd
      have hvd : vd p d xt = vd p d (x i) + t * (vd p d xb - vd p d (x i)) := by
        rw [vd_lin]; ring
      have hsd : ∑ j, st j * vd p d (y j) = (∑ j, s i j * vd p d (y j)) + t * (vd p d xb - vd p d (x i)) := by
        simp only [st, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [← hΔ_div d (E.mem_laterDates.2 hd), Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have horig := (hz.2.2.2.2.2.1 i).2.2.2.2.1 d hd
      linarith
    have hopt := (hz.2.2.2.2.2.1 i).2.2.2.2.2.1 xt (h i) st hxt0 (hz.2.2.2.2.2.1 i).2.1 hs_nn hbud0 hbudD
    exact absurd hopt (not_le.2 (hss i (x i) xb hlt t ht0 ht1))
  -- Weak cost inequality from local non-satiation
  have hweak_cost : ∀ i, val pHat (x i) ≤ val pHat (x' i) := by
    intro i
    by_contra hlt
    have hε : 0 < val pHat (x i) - val pHat (x' i) := sub_pos.2 (not_le.1 hlt)
    obtain ⟨x'', hx''0, hx''c, hx''u⟩ := hlns i (x' i) (hx'0 i) pHat _ hε
    have hgt : val pHat (x i) < val pHat x'' :=
      hstrict_cost i x'' hx''0 (lt_of_le_of_lt (hweak i) hx''u)
    linarith
  -- Contradict any strict Pareto improvement k
  intro k hk
  have hk_strict : val pHat (x k) < val pHat (x' k) := hstrict_cost k (x' k) (hx'0 k) hk
  have hsum_lt : ∑ i, val pHat (x i) < ∑ i, val pHat (x' i) :=
    Finset.sum_lt_sum (fun i _ => hweak_cost i) ⟨k, Finset.mem_univ k, hk_strict⟩
  have hres_le : ∀ d, ∑ i, vd p d (x' i) - ∑ i, vd p d (x i) ≤ ∑ j, vd p d (y' j) - ∑ j, vd p d (y j) := by
    intro d
    have hpnn : ∀ g, 0 ≤ p (d, g) := fun g => (PFin_nonneg hz.1).1 (d, g)
    have hgx' : ∑ i, vd p d (x' i) = ∑ g, p (d, g) * ∑ i, x' i (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgx : ∑ i, vd p d (x i) = ∑ g, p (d, g) * ∑ i, x i (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgy' : ∑ j, vd p d (y' j) = ∑ g, p (d, g) * ∑ j, y' j (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    have hgy : ∑ j, vd p d (y j) = ∑ g, p (d, g) * ∑ j, y j (d, g) := by
      unfold vd; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)
    rw [hgx', hgx, hgy', hgy, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hpnn g)
    by_cases hd : d = E.d₀
    · subst hd; linarith [hclr0 g, hfeas0 g]
    · linarith [hclrD d hd g, hfeasD d hd g]
  have htotal_le : ∑ i, val pHat (x' i) - ∑ i, val pHat (x i)
      ≤ ∑ j, (∑ d, lw d * vd p d (y' j)) - ∑ j, (∑ d, lw d * vd p d (y j)) := by
    simp only [hval_pHat]
    rw [Finset.sum_comm (s := Finset.univ) (f := fun i d => lw d * vd p d (x' i)),
        Finset.sum_comm (s := Finset.univ) (f := fun i d => lw d * vd p d (x i)),
        Finset.sum_comm (s := Finset.univ) (f := fun j d => lw d * vd p d (y' j)),
        Finset.sum_comm (s := Finset.univ) (f := fun j d => lw d * vd p d (y j)),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hres_le d) (hlwpos d).le
  have hy_opt_sum : ∑ j, (∑ d, lw d * vd p d (y' j)) ≤ ∑ j, (∑ d, lw d * vd p d (y j)) :=
    Finset.sum_le_sum (fun j _ => hy_lwopt j (y' j) (hy' j))
  linarith

end LiquidGE

/-! ### Part 4: Concrete capitalized efficiency witness (`liquidEffEconomy`) -/

section ConcreteWitnessAndLimits

/-- Smooth, globally concave, strictly increasing log utility on `ℝ`: `log (t + 1)` on `[0, ∞)` and `t` below `0`. -/
def uLog1 (t : ℝ) : ℝ := Real.log (max t 0 + 1) + min t 0

private lemma uLog1_eq_ite (t : ℝ) : uLog1 t = if 0 ≤ t then Real.log (t + 1) else t := by
  unfold uLog1
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, max_eq_left ht, min_eq_right ht, add_zero]
  · have hlt : t ≤ 0 := (not_le.1 ht).le
    rw [ite_eq_right ht, max_eq_right hlt, min_eq_left hlt]; norm_num

theorem uLog1_continuous : Continuous uLog1 := by
  unfold uLog1
  refine (Continuous.log ((continuous_id.max continuous_const).add continuous_const) (fun t => ?_)).add
    (continuous_id.min continuous_const)
  dsimp only [Pi.add_apply, id_eq]
  have h : (0 : ℝ) ≤ max t 0 := le_max_right t 0
  linarith

theorem uLog1_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uLog1 b ≤ uLog1 a + (1 / (a + 1)) * (b - a) := by
  rw [uLog1_eq_ite, uLog1_eq_ite, ite_eq_left ha, ite_eq_left hb]
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hlog : Real.log ((b + 1) / (a + 1)) ≤ (b + 1) / (a + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb1 ha1)
  rw [Real.log_div hb1.ne' ha1.ne'] at hlog
  have hrew : (b + 1) / (a + 1) - 1 = (1 / (a + 1)) * (b - a) := by field_simp [ha1.ne']; ring
  linarith

theorem uLog1_strictMono : StrictMono uLog1 := by
  intro a b hab
  rw [uLog1_eq_ite, uLog1_eq_ite]
  split_ifs with ha hb
  · exact Real.log_lt_log (by linarith) (by linarith)
  · linarith
  · have hlt : a < 0 := not_le.1 ha
    have h0 : 0 ≤ Real.log (b + 1) := Real.log_nonneg (by linarith)
    linarith
  · exact hab

theorem uLog1_concave : ConcaveOn ℝ Set.univ uLog1 := by
  have htan : ∀ w z : ℝ, uLog1 z ≤ uLog1 w + (if 0 ≤ w then 1 / (w + 1) else 1) * (z - w) := by
    intro w z
    by_cases hw : 0 ≤ w
    · rw [ite_eq_left hw]
      by_cases hz : 0 ≤ z
      · exact uLog1_tangent hw hz
      · rw [uLog1_eq_ite, uLog1_eq_ite, ite_eq_left hw, ite_eq_right hz]
        have h5 : Real.log (1 / (w + 1)) ≤ 1 / (w + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith))
        rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at h5
        have h6 : w / (w + 1) ≤ Real.log (w + 1) := by
          have : -(1 / (w + 1) - 1) = w / (w + 1) := by field_simp; ring
          linarith
        have h7 : 0 ≤ (-z) * (w / (w + 1)) := mul_nonneg (by linarith) (div_nonneg hw (by linarith))
        have h8 : Real.log (w + 1) + 1 / (w + 1) * (z - w) - z
            = (Real.log (w + 1) - w / (w + 1)) + (-z) * (w / (w + 1)) := by
          field_simp; ring
        linarith
    · rw [ite_eq_right hw]
      by_cases hz : 0 ≤ z
      · rw [uLog1_eq_ite, uLog1_eq_ite, ite_eq_right hw, ite_eq_left hz]
        have h4 := Real.log_le_sub_one_of_pos (show 0 < z + 1 by linarith)
        linarith
      · rw [uLog1_eq_ite, uLog1_eq_ite, ite_eq_right hw, ite_eq_right hz]; linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set w := a * x + b * y
  set m := if 0 ≤ w then (1 : ℝ) / (w + 1) else 1
  have h1 := mul_le_mul_of_nonneg_left (htan w x) ha
  have h2 := mul_le_mul_of_nonneg_left (htan w y) hb
  have h3 : a * (uLog1 w + m * (x - w)) + b * (uLog1 w + m * (y - w)) = uLog1 w := by
    have : a * (x - w) + b * (y - w) = 0 := by
      simp only [w]; linear_combination -(a * x + b * y) * hab
    linear_combination uLog1 w * hab + m * this
  linarith

/-- Utility of household `i` in `liquidEffEconomy` and `inalienableEconomy`:
`false` values date-1 3× (`uLog1 x₀ + 3 uLog1 x₁`); `true` values date-0 3× (`3 uLog1 x₀ + uLog1 x₁`). -/
def logU (i : Bool) (x : Bool × Unit → ℝ) : ℝ :=
  if i then 3 * uLog1 (x (false, ())) + uLog1 (x (true, ()))
  else uLog1 (x (false, ())) + 3 * uLog1 (x (true, ()))

theorem logU_cont (i : Bool) : Continuous (logU i) := by
  cases i
  · change Continuous (fun x : Bool × Unit → ℝ => uLog1 (x (false, ())) + 3 * uLog1 (x (true, ())))
    exact (uLog1_continuous.comp (continuous_apply (false, ()))).add
      (continuous_const.mul (uLog1_continuous.comp (continuous_apply (true, ()))))
  · change Continuous (fun x : Bool × Unit → ℝ => 3 * uLog1 (x (false, ())) + uLog1 (x (true, ())))
    exact (continuous_const.mul (uLog1_continuous.comp (continuous_apply (false, ())))).add
      (uLog1_continuous.comp (continuous_apply (true, ())))

theorem logU_concave (i : Bool) : ConcaveOn ℝ Set.univ (logU i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h0 := uLog1_concave.2 (Set.mem_univ (x (false, ()))) (Set.mem_univ (y (false, ()))) ha hb hab
  have h1 := uLog1_concave.2 (Set.mem_univ (x (true, ()))) (Set.mem_univ (y (true, ()))) ha hb hab
  simp only [smul_eq_mul] at h0 h1 ⊢
  cases i
  · simp only [logU, Bool.false_eq_true, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [logU, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

theorem logU_mono (i : Bool) (x : Bool × Unit → ℝ) (s : Bool × Unit) (ε : ℝ) (hε : 0 < ε) :
    logU i x < logU i (x + Pi.single s ε) := by
  obtain ⟨d, ⟨⟩⟩ := s
  have hne1 : ((false, ()) : Bool × Unit) ≠ (true, ()) := by decide
  have hne2 : ((true, ()) : Bool × Unit) ≠ (false, ()) := by decide
  cases i <;> cases d
  · simp only [logU, Bool.false_eq_true, ite_false, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne2, add_zero]
    linarith [uLog1_strictMono (show x (false, ()) < x (false, ()) + ε by linarith)]
  · simp only [logU, Bool.false_eq_true, ite_false, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne1, add_zero]
    linarith [uLog1_strictMono (show x (true, ()) < x (true, ()) + ε by linarith)]
  · simp only [logU, ite_true, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne2, add_zero]
    linarith [uLog1_strictMono (show x (false, ()) < x (false, ()) + ε by linarith)]
  · simp only [logU, ite_true, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne1, add_zero]
    linarith [uLog1_strictMono (show x (true, ()) < x (true, ()) + ε by linarith)]

/-- Production set producing up to `8` units of date-1 output with zero date-0 input. -/
def capY : Set (Bool × Unit → ℝ) :=
  {y | y (false, ()) = 0 ∧ 0 ≤ y (true, ()) ∧ y (true, ()) ≤ 8}

theorem capY_compact : IsCompact capY := by
  have hsub : capY ⊆ Set.pi Set.univ (fun s : Bool × Unit => Set.Icc (0 : ℝ) 8) := by
    intro y hy ⟨d, ⟨⟩⟩ _
    cases d
    · rw [hy.1]; exact ⟨le_rfl, by norm_num⟩
    · exact hy.2
  have hcl : IsClosed capY := by
    have h1 : IsClosed {y : Bool × Unit → ℝ | y (false, ()) = 0} :=
      isClosed_eq (continuous_apply (false, ())) continuous_const
    have h2 : IsClosed {y : Bool × Unit → ℝ | 0 ≤ y (true, ())} :=
      isClosed_le continuous_const (continuous_apply (true, ()))
    have h3 : IsClosed {y : Bool × Unit → ℝ | y (true, ()) ≤ 8} :=
      isClosed_le (continuous_apply (true, ())) continuous_const
    exact h1.inter (h2.inter h3)
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hcl hsub

theorem capY_convex : Convex ℝ capY := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [capY, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by rw [hy₁.1, hy₂.1]; ring, add_nonneg (mul_nonneg ha hy₁.2.1) (mul_nonneg hb hy₂.2.1),
    by nlinarith [hy₁.2.2, hy₂.2.2]⟩

/-- **Capitalized liquid economy:** total resources `(10, 10)` with `8` date-1 units capitalized
inside enterprise `()` (`θ₀ false = 1/8`, `θ₀ true = 7/8`). -/
def liquidEffEconomy : OwnershipEconomy Bool Unit Unit Bool Unit where
  d₀ := false
  U := logU
  U_cont := logU_cont
  U_qc := fun i => (logU_concave i).quasiconcaveOn
  ω := fun i s => if i then (if s.1 then 1 else 2) else (if s.1 then 1 else 8)
  ω_pos := fun i ⟨d, _⟩ => by cases i <;> cases d <;> norm_num
  θ₀ := fun i _ => if i then 7 / 8 else 1 / 8
  θ₀_pos := fun i _ => by cases i <;> norm_num
  θ₀_sum := fun _ => by simp only [Fintype.sum_bool]; norm_num
  Y := fun _ => capY
  Y_compact := fun _ => capY_compact
  Y_convex := fun _ => capY_convex
  Y_zero := fun _ => ⟨rfl, le_rfl, by norm_num⟩
  c₀ := fun _ _ => 0
  Y_call₀ := fun _ y hy _ => by rw [hy.1]; norm_num
  funded₀ := fun i _ => by cases i <;> norm_num
  Y_op := fun _ y hy d hd => ⟨y, hy, fun _ _ => rfl, fun ⟨⟩ => by
    cases d
    · exact absurd rfl hd
    · exact hy.2.1⟩
  K := fun _ => 2
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ h => by simp only [smul_eq_mul]; linarith⟩
  βe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 4
  Lfal := fun _ _ _ => 1 / 4
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hfilt]; norm_num
  γ := fun _ _ _ => 1 / 2
  γ_nonneg := fun _ _ _ => by norm_num
  γ_sum := fun _ _ => by simp only [Fintype.sum_bool]; norm_num
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

/-- Explicit interior liquid equilibrium witness for `liquidEffEconomy`. -/
def pvEff : ((Bool × Unit) ⊕ Unit) → ℝ := fun k => match k with
  | Sum.inl (false, ()) => 1 / 9
  | Sum.inl (true, ()) => 1
  | Sum.inr () => 8 / 9

def xEff : Bool → Bool × Unit → ℝ := fun i s =>
  if i then (if s.1 then 2 else 8) else (if s.1 then 8 else 2)

def sEff : Bool → Unit → ℝ := fun i _ => if i then 1 / 8 else 7 / 8

def yEff : Unit → Bool × Unit → ℝ := fun _ s => if s.1 then 8 else 0

def uEff : Unit → FundPlan Unit Bool Unit := fun _ =>
  (fun _ => 7 / 4, fun d _ => if d then 1 / 4 else 0, 1)

def autarkyEff : Bool → Bool × Unit → ℝ := fun i s =>
  liquidEffEconomy.ω i s + liquidEffEconomy.θ₀ i () * yEff () s

/-- **Capitalized efficiency witness:** `zEff = (pvEff, xEff, 0, sEff, yEff, uEff)` is a full
liquid integrated ownership equilibrium of `liquidEffEconomy` with strictly interior post-trade
ownership (`s false = 7/8`, `s true = 1/8`), strictly positive equity price `v = 8/9`, exact
clearing in every market, strict utility gains over autarky for BOTH households, AND global
Pareto efficiency proved via `liquid_ownership_pareto_efficient`. -/
theorem capitalized_liquid_efficient_witness :
    let z : LiqEqTuple Bool Unit Unit Bool Unit := (pvEff, xEff, 0, sEff, yEff, uEff)
    IsLiquidEq liquidEffEconomy z ∧
    (∀ i, 0 < sEff i ()) ∧
    (∀ i, liquidEffEconomy.U i (autarkyEff i) < liquidEffEconomy.U i (xEff i)) ∧
    (∀ (x' : Bool → Bool × Unit → ℝ) (y' : Unit → Bool × Unit → ℝ),
      (∀ j, y' j ∈ liquidEffEconomy.Y j) → (∀ i dg, 0 ≤ x' i dg) →
      (∀ g, ∑ i, x' i (false, g) ≤ (∑ i, liquidEffEconomy.ω i (false, g)) + ∑ j, y' j (false, g)) →
      (∀ d, d ≠ false → ∀ g, ∑ i, x' i (d, g) ≤ (∑ i, liquidEffEconomy.ω i (d, g)) + ∑ j, y' j (d, g)) →
      (∀ i, liquidEffEconomy.U i (xEff i) ≤ liquidEffEconomy.U i (x' i)) →
      ∀ i, ¬ liquidEffEconomy.U i (xEff i) < liquidEffEconomy.U i (x' i)) := by
  intro z
  have hlater : liquidEffEconomy.laterDates = {true} := by decide
  have hd0 : liquidEffEconomy.d₀ = false := rfl
  have hpv : pvEff ∈ PFin Bool Unit Unit false := by
    refine ⟨⟨fun k => ?_, ?_⟩, fun d hd => ⟨fun ⟨⟩ => ?_, ?_⟩⟩
    · rcases k with ⟨⟨⟩⟩ | ⟨⟩ <;> (simp only [block0, pvEff]; norm_num)
    · rw [Fintype.sum_sum_type]; simp [block0, pvEff]; norm_num
    · cases d
      · exact absurd rfl hd
      · simp [blockD, pvEff]
    · cases d
      · exact absurd rfl hd
      · simp [blockD, pvEff]
  have hret : retrFin liquidEffEconomy.d₀ pvEff = pvEff := retrFin_fix false pvEff hpv
  have hvd0 : ∀ a : Bool × Unit → ℝ, vd (pg pvEff) false a = (1 / 9) * a (false, ()) := fun a => by
    simp [vd, pg, pvEff]
  have hvd1 : ∀ a : Bool × Unit → ℝ, vd (pg pvEff) true a = a (true, ()) := fun a => by
    simp [vd, pg, pvEff]
  have hval0 : ∀ a : Unit → ℝ, val (blockD pvEff false) a = (1 / 9) * a () := fun a => by
    simp [val, blockD, pvEff]
  have hval1 : ∀ a : Unit → ℝ, val (blockD pvEff true) a = a () := fun a => by
    simp [val, blockD, pvEff]
  have hyEff_mem : yEff () ∈ liquidEffEconomy.Y () := by
    simp [liquidEffEconomy, capY, yEff]
  have hve : ve pvEff () = 8 / 9 := rfl
  -- Verify fund optimality at uEff
  have hu_feas : uEff () ∈ liquidEffEconomy.fundFeas () pvEff := by
    refine ⟨fun _ => by simp [uEff]; norm_num, fun d _ => by
        cases d
        · simp [uEff]
        · simp only [uEff, ite_true]; norm_num,
      fun _ => by rw [hd0]; simp [uEff], ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [hlater]; simp [uEff, liquidEffEconomy]; norm_num
    · rw [hlater, Finset.mem_singleton] at hd; subst hd
      unfold OwnershipEconomy.icRes; rw [hret, hval1, hval1]
      change (1 - (1 : ℝ)) * (1 / 4 + 1 / 2) - 1 / 2 ≤ 0; norm_num
    · rw [hlater, Finset.mem_singleton] at hd; subst hd
      unfold OwnershipEconomy.resRes; rw [hret, hval1, hval1, hval1]
      change (1 / 4 : ℝ) + (1 - 1) * (1 / 4) - 1 / 4 ≤ 0; norm_num
  have hu_opt : ∀ u' ∈ liquidEffEconomy.fundFeas () pvEff,
      liquidEffEconomy.fundObj () pvEff yEff u' ≤ liquidEffEconomy.fundObj () pvEff yEff (uEff ()) := by
    intro u' hu'
    unfold OwnershipEconomy.fundObj
    rw [hret, hlater, hd0]
    simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1, hval1, hval0, hve]
    have hy1 : yEff () (true, ()) = 8 := rfl
    rw [hy1, max_eq_left (by norm_num : (0 : ℝ) ≤ 8)]
    have hsc : u'.1 () + u'.2.1 true () = 2 := by
      have hs := hu'.2.2.2.2.1; rw [hlater] at hs
      simpa [liquidEffEconomy] using hs
    have hrr := hu'.2.2.2.2.2.2 true (by rw [hlater]; simp)
    unfold OwnershipEconomy.resRes at hrr; rw [hret, hval1, hval1, hval1] at hrr
    change (1 / 4 : ℝ) + (1 - u'.2.2) * (1 / 4) - u'.2.1 true () ≤ 0 at hrr
    have hσ1 : u'.2.2 ≤ 1 := hu'.2.2.2.1.2
    change (u'.1 () * 8 + u'.2.1 true ()) - (8 / 9 * u'.1 () + 1 / 9 * u'.2.1 true ())
        + ((1 - u'.2.2 / 2) * (1 / 4) - (1 - u'.2.2) * (1 / 4))
      ≤ ((7 / 4 : ℝ) * 8 + 1 / 4) - (8 / 9 * (7 / 4) + 1 / 9 * (1 / 4))
        + ((1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))
    linarith
  -- Verify full IsLiquidEq liquidEffEconomy (pvEff, xEff, 0, sEff, yEff, uEff)
  have hz_eq : IsLiquidEq liquidEffEconomy (pvEff, xEff, 0, sEff, yEff, uEff) := by
    refine ⟨hpv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟩
      refine ⟨hyEff_mem, fun y' hy' => ?_, ?_, fun d hd => ?_, fun hcall => ?_⟩
      · have hv1 : val (pg pvEff) y' = y' (true, ()) := by
          unfold val; rw [Fintype.sum_prod_type]; simp [pg, pvEff, hy'.1]
        have hv2 : val (pg pvEff) (yEff ()) = 8 := by
          unfold val; rw [Fintype.sum_prod_type]; simp [pg, pvEff, yEff]
        linarith [hy'.2.2]
      · unfold val; rw [Fintype.sum_prod_type]; simp [pg, pvEff, yEff]
      · cases d
        · exact absurd rfl hd
        · rw [hvd1]; simp [yEff]
      · exfalso
        have hcall0 : callV (fun d => vd (pg pvEff) d (yEff ())) = 0 := by
          unfold callV; rw [Fintype.sum_bool]; simp [hvd0, hvd1, yEff]
        linarith
    · intro ⟨⟩
      refine ⟨⟨hu_feas, hu_opt⟩, ?_⟩
      simp [hlater, val]
    · intro ⟨⟩ d hd
      cases d
      · exact absurd rfl hd
      · refine ⟨by simp [val], ?_⟩
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hvd1, hval1]
        change 0 ≤ (7 / 4 : ℝ) * 8 + (1 / 4 - (1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))
        norm_num
    · intro ⟨⟩
      refine ⟨fun d hd => ?_, fun hB => ?_⟩
      · cases d
        · exact absurd rfl hd
        · refine ⟨?_, ?_⟩
          · unfold ClaimsIncentive.gain; rw [hval1, hval1]
            change (1 - (1 - (1 - (1 : ℝ)))) * (1 / 4) - (1 - (1 - 1)) * (1 / 2) ≤ 0; norm_num
          · simp [val]
      · exfalso; simp at hB
    · intro i
      have hq : ve pvEff () * (uEff ()).1 () + val (blockD pvEff false) ((uEff ()).2.1 true) = 19 / 12 := by
        rw [hve, hval0]; change 8 / 9 * (7 / 4) + 1 / 9 * (1 / 4) = 19 / 12; norm_num
      have hdiv : (uEff ()).1 () * vd (pg pvEff) true (yEff ())
          + (val (blockD pvEff true) ((uEff ()).2.1 true)
            - (1 - liquidEffEconomy.βe () (uEff ()).2.2) * val (blockD pvEff true) (liquidEffEconomy.Lhon () true)
            - liquidEffEconomy.αe () (uEff ()).2.2 * val (blockD pvEff true) (liquidEffEconomy.Lfal () true)) = 113 / 8 := by
        rw [hvd1, hval1, hval1, hval1]
        change (7 / 4 : ℝ) * 8 + (1 / 4 - (1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4)) = 113 / 8; norm_num
      refine ⟨fun ⟨d, _⟩ => by cases i <;> cases d <;> simp [xEff],
        fun _ => le_rfl, fun _ => by
          cases i
          · change (0 : ℝ) ≤ 7 / 8; norm_num
          · change (0 : ℝ) ≤ 1 / 8; norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd0]
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Pi.zero_apply,
          mul_zero, add_zero, hvd0, hve]
        cases i
        · change 1 / 9 * (2 : ℝ) + 8 / 9 * (7 / 8) ≤ 1 / 9 * 8 + 1 / 8 * (8 / 9 + 1 / 9 * 0); norm_num
        · change 1 / 9 * (8 : ℝ) + 8 / 9 * (1 / 8) ≤ 1 / 9 * 2 + 7 / 8 * (8 / 9 + 1 / 9 * 0); norm_num
      · intro d hd
        cases d
        · exact absurd rfl hd
        · simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
            Pi.zero_apply, add_zero, zero_mul, hvd1]
          cases i
          · change (8 : ℝ) ≤ 1 + 7 / 8 * 8; norm_num
          · change (2 : ℝ) ≤ 1 + 1 / 8 * 8; norm_num
      · intro x' h' s' hx'0 hh'0 _ hb0 hbD
        have hb0' : (1 / 9) * x' (false, ()) + (19 / 12) * h' () + (8 / 9) * s' () ≤ 1 := by
          rw [hd0] at hb0
          simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hlater,
            hvd0, hve] at hb0
          rw [hve] at hq
          rw [hq] at hb0
          cases i
          · change 1 / 9 * x' (false, ()) + 19 / 12 * h' () + 8 / 9 * s' ()
              ≤ 1 / 9 * 8 + 1 / 8 * (8 / 9 + 1 / 9 * 0) at hb0; linarith
          · change 1 / 9 * x' (false, ()) + 19 / 12 * h' () + 8 / 9 * s' ()
              ≤ 1 / 9 * 2 + 7 / 8 * (8 / 9 + 1 / 9 * 0) at hb0; linarith
        have hb1' : x' (true, ()) ≤ 1 + 8 * s' () + (113 / 8) * h' () := by
          have hb1 := hbD true (by decide)
          simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
            Pi.zero_apply, add_zero, zero_mul, zero_add] at hb1
          rw [hdiv, hvd1, hvd1, hvd1] at hb1
          cases i
          · change x' (true, ()) ≤ 1 + s' () * 8 + h' () * (113 / 8) at hb1; linarith
          · change x' (true, ()) ≤ 1 + s' () * 8 + h' () * (113 / 8) at hb1; linarith
        have hsum10 : x' (false, ()) + x' (true, ()) ≤ 10 := by
          have hh0 := hh'0 ()
          linarith
        have ht0 := uLog1_tangent (show (0 : ℝ) ≤ 2 by norm_num) (hx'0 (false, ()))
        have ht1 := uLog1_tangent (show (0 : ℝ) ≤ 8 by norm_num) (hx'0 (true, ()))
        have ht2 := uLog1_tangent (show (0 : ℝ) ≤ 8 by norm_num) (hx'0 (false, ()))
        have ht3 := uLog1_tangent (show (0 : ℝ) ≤ 2 by norm_num) (hx'0 (true, ()))
        cases i
        · change uLog1 (x' (false, ())) + 3 * uLog1 (x' (true, ())) ≤ uLog1 2 + 3 * uLog1 8; linarith
        · change 3 * uLog1 (x' (false, ())) + uLog1 (x' (true, ())) ≤ 3 * uLog1 8 + uLog1 2; linarith
      · rw [hd0]
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hvd0, hve]
        cases i
        · change (0 : ℝ) < 1 / 9 * 8 + 1 / 8 * (8 / 9 + 1 / 9 * 0); norm_num
        · change (0 : ℝ) < 1 / 9 * 2 + 7 / 8 * (8 / 9 + 1 / 9 * 0); norm_num
      · intro d hd
        cases d
        · exact absurd rfl hd
        · simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
            Pi.zero_apply, add_zero, zero_mul, hvd1]
          cases i
          · change (0 : ℝ) < 1 + 7 / 8 * 8; norm_num
          · change (0 : ℝ) < 1 + 1 / 8 * 8; norm_num
    · intro ⟨⟩; rw [hd0]
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
        Pi.zero_apply, add_zero, zero_mul, hlater]
      change (8 + 2 : ℝ) ≤ (2 + 8) + 0; norm_num
    · intro ⟨⟩
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
        Pi.zero_apply, add_zero, zero_mul]
      change (1 / 8 + 7 / 8 : ℝ) ≤ 1; norm_num
    · intro d hd ⟨⟩
      cases d
      · exact absurd rfl hd
      · simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
          Pi.zero_apply, add_zero, zero_mul]
        change (2 + 8 : ℝ) ≤ (1 + 1) + 8; norm_num
  refine ⟨hz_eq, fun i => by
      cases i
      · change (0 : ℝ) < 7 / 8; norm_num
      · change (0 : ℝ) < 1 / 8; norm_num, ?_, ?_⟩
  · -- Strict utility gain over autarky for both households
    have h28 : uLog1 2 < uLog1 8 := uLog1_strictMono (by norm_num)
    intro i
    cases i
    · change uLog1 (8 + 1 / 8 * 0) + 3 * uLog1 (1 + 1 / 8 * 8) < uLog1 2 + 3 * uLog1 8
      norm_num; linarith
    · change 3 * uLog1 (2 + 7 / 8 * 0) + uLog1 (1 + 7 / 8 * 8) < 3 * uLog1 8 + uLog1 2
      norm_num; linarith
  · -- Global Pareto efficiency directly from `liquid_ownership_pareto_efficient`
    intro x' y' hy' hx'0 hfeas0 hfeasD hweak
    refine liquid_ownership_pareto_efficient liquidEffEconomy hz_eq
      (fun i => semistrict_of_concave (logU i) (logU_concave i))
      (fun i x0 hx0 p' ε hε => ?_)
      (fun d => if d then 1 / 9 else 1) rfl (fun d => by cases d <;> norm_num)
      {()}
      (fun j _ => by
        rw [hlater, Finset.sum_singleton, hve, hvd1]
        change 8 / 9 = (1 / 9 : ℝ) * 8; norm_num)
      (fun d hd => ⟨fun _ => 1 / 8, fun j hj => absurd (Finset.mem_singleton.2 rfl) hj,
        fun d' hd' => by
          rw [hlater, Finset.mem_singleton] at hd hd'; subst hd; subst hd'
          simp only [Finset.sum_singleton, ite_true, hvd1]
          change (1 / 8 : ℝ) * 8 = 1; norm_num⟩)
      (fun i _ _ => by
        cases i
        · change (0 : ℝ) < 7 / 8; norm_num
        · change (0 : ℝ) < 1 / 8; norm_num)
      (fun ⟨⟩ y0 hy0 => by
        simp only [Fintype.sum_bool, hvd0, hvd1, hy0.1, ite_true, Bool.false_eq_true, ite_false]
        change (1 / 9 : ℝ) * y0 (true, ()) + 1 * (1 / 9 * 0) ≤ 1 / 9 * 8 + 1 * (1 / 9 * 0)
        linarith [hy0.2.2])
      (fun ⟨⟩ => by
        rw [hd0]
        simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton,
          PUnit.default_eq_unit, Pi.zero_apply, add_zero, zero_mul, hlater]
        change (8 + 2 : ℝ) = (2 + 8) + 0; norm_num)
      (fun d hd ⟨⟩ => by
        cases d
        · exact absurd rfl hd
        · simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton,
            PUnit.default_eq_unit, Pi.zero_apply, add_zero, zero_mul]
          change (2 + 8 : ℝ) = (1 + 1) + 8; norm_num)
      x' y' hy' hx'0
      (fun g => by
        rw [hd0]
        have h0 : ∑ f : Unit, ∑ d ∈ liquidEffEconomy.laterDates,
            (∑ i : Bool, (0 : Bool → Unit → ℝ) i f) * (uEff f).2.1 d g = 0 := by simp
        dsimp only; rw [h0, add_zero]; exact hfeas0 g)
      (fun d hd g => by
        have h0 : ∑ f : Unit, (∑ i : Bool, (0 : Bool → Unit → ℝ) i f) * (uEff f).2.1 d g = 0 := by simp
        dsimp only; rw [h0, add_zero]; exact hfeasD d hd g)
      hweak
    -- Local non-satiation of logU
    let δ : ℝ := ε / (2 * (|p' (false, ())| + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨x0 + Pi.single (false, ()) δ, fun ⟨d, ⟨⟩⟩ => ?_, ?_, logU_mono i x0 (false, ()) δ hδ⟩
    · cases d
      · simp [Pi.add_apply]; linarith [hx0 (false, ())]
      · simp [Pi.add_apply, hx0 (true, ())]
    · have hv : val p' (x0 + Pi.single (false, ()) δ) = val p' x0 + p' (false, ()) * δ := by
        unfold val; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp
        ring
      have hbd : p' (false, ()) * δ ≤ |p' (false, ())| * δ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
      have hbd2 : |p' (false, ())| * δ < ε := by
        have hden : (0 : ℝ) < 2 * (|p' (false, ())| + 1) := by positivity
        have hle : |p' (false, ())| < 2 * (|p' (false, ())| + 1) := by linarith [abs_nonneg (p' (false, ()))]
        calc |p' (false, ())| * (ε / (2 * (|p' (false, ())| + 1)))
            < (2 * (|p' (false, ())| + 1)) * (ε / (2 * (|p' (false, ())| + 1))) :=
              mul_lt_mul_of_pos_right hle (div_pos hε hden)
          _ = ε := mul_div_cancel₀ ε hden.ne'
      linarith

/-! ### Part 5: Failure counterexample 1 — inalienable future income -/

/-- **Inalienable-income economy:** exact same preferences `logU` and exact same aggregate physical
resources `(10, 10)` as `liquidEffEconomy`, but the `8` date-1 units are inalienable endowments
(`Y = {0}`) rather than capitalized tradable enterprise shares. -/
def inalienableEconomy : OwnershipEconomy Bool Unit Unit Bool Unit where
  d₀ := false
  U := logU
  U_cont := logU_cont
  U_qc := fun i => (logU_concave i).quasiconcaveOn
  ω := fun i s => if i then (if s.1 then 8 else 2) else (if s.1 then 2 else 8)
  ω_pos := fun i ⟨d, _⟩ => by cases i <;> cases d <;> norm_num
  θ₀ := fun _ _ => 1 / 2
  θ₀_pos := fun _ _ => by norm_num
  θ₀_sum := fun _ => by simp only [Fintype.sum_bool]; norm_num
  Y := fun _ => {(0 : Bool × Unit → ℝ)}
  Y_compact := fun _ => isCompact_singleton
  Y_convex := fun _ => convex_singleton 0
  Y_zero := fun _ => rfl
  c₀ := fun _ _ => 0
  Y_call₀ := fun _ _ hy _ => by rw [Set.mem_singleton_iff.1 hy]; norm_num
  funded₀ := fun i _ => by cases i <;> norm_num
  Y_op := fun _ y hy _ _ => ⟨y, hy, fun _ _ => rfl, fun _ => by rw [Set.mem_singleton_iff.1 hy]; rfl⟩
  K := fun _ => 2
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ h => by simp only [smul_eq_mul]; linarith⟩
  βe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 4
  Lfal := fun _ _ _ => 1 / 4
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hfilt]; norm_num
  γ := fun i _ _ => if i then 1 else 0
  γ_nonneg := fun i _ _ => by cases i <;> norm_num
  γ_sum := fun _ _ => by simp
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

/-- Physically feasible Pareto-improving allocation for `inalienableEconomy`:
`false ↦ (2, 9)`, `true ↦ (8, 1)` (zero storage needed). -/
def inalienSwap (i : Bool) : Bool × Unit → ℝ :=
  fun s => if i then (if s.1 then 1 else 8) else (if s.1 then 9 else 2)

/-- **Failure counterexample 1 (inalienable future income):** even with full secondary ownership
liquidity, every liquid equilibrium of `inalienableEconomy` is strictly Pareto-dominated by
`inalienSwap`, because household `true`'s date-1 endowment is not capitalized as tradable
enterprise ownership. -/
theorem inalienable_income_inefficient
    (z : LiqEqTuple Bool Unit Unit Bool Unit) (hz : IsLiquidEq inalienableEconomy z) :
    (∀ i dg, 0 ≤ inalienSwap i dg) ∧
    (∑ i : Bool, inalienSwap i (false, ()) = ∑ i : Bool, inalienableEconomy.ω i (false, ())) ∧
    (∑ i : Bool, inalienSwap i (true, ()) = ∑ i : Bool, inalienableEconomy.ω i (true, ())) ∧
    (∀ i : Bool, inalienableEconomy.U i (z.2.1 i) < inalienableEconomy.U i (inalienSwap i)) := by
  rcases z with ⟨pv, x, h, s, y, u⟩
  dsimp only at hz ⊢
  have hpv : pv ∈ PFin Bool Unit Unit false := hz.1
  have hd0 : inalienableEconomy.d₀ = false := rfl
  have hlater : inalienableEconomy.laterDates = {true} := by decide
  have hret : retrFin inalienableEconomy.d₀ pv = pv := retrFin_fix false pv hpv
  have hy0 : y () = 0 := Set.mem_singleton_iff.1 (hz.2.1 ()).1
  have hp1_raw : pv (Sum.inl (true, ())) = 1 := by
    have h1 := (hpv.2 true (by decide)).2; simpa [blockD] using h1
  have hval1 : ∀ a : Unit → ℝ, val (blockD pv true) a = a () := fun a => by simp [val, blockD, hp1_raw]
  have hval0 : ∀ a : Unit → ℝ, val (blockD pv false) a = pg pv (false, ()) * a () := fun a => by
    simp [val, blockD, pg]
  have hvd1 : ∀ a : Bool × Unit → ℝ, vd (pg pv) true a = a (true, ()) := fun a => by
    simp [vd, pg, hp1_raw]
  have hvd0 : ∀ a : Bool × Unit → ℝ, vd (pg pv) false a = pg pv (false, ()) * a (false, ()) := fun a => by
    simp [vd]
  have hp0v : pg pv (false, ()) + ve pv () = 1 := by
    have h1 := hpv.1.2; rw [Fintype.sum_sum_type] at h1
    simpa [block0, pg, ve] using h1
  have hsm := liquid_strict_monotone_clearing inalienableEconomy logU_mono hz
  have hp0_pos : 0 < pg pv (false, ()) := hsm.1 (false, ())
  have hv_nn : 0 ≤ ve pv () := (PFin_nonneg hpv).2 ()
  -- With Y = {0}, enterprise equity pays 0 at date 1, forcing v () = 0
  have hv0 : ve pv () = 0 := by
    rcases hv_nn.lt_or_eq with hvpos | hveq
    · exfalso
      -- Every household must choose s i () = 0 since equity pays 0 and costs v > 0
      have hs0 : ∀ i : Bool, s i () = 0 := by
        intro i
        have hsnn : 0 ≤ s i () := (hz.2.2.2.2.2.1 i).2.2.1 ()
        by_contra hne
        have hspos : 0 < s i () := lt_of_le_of_ne hsnn (Ne.symm hne)
        let δ : ℝ := ve pv () * s i () / pg pv (false, ())
        have hδ : 0 < δ := div_pos (mul_pos hvpos hspos) hp0_pos
        let x' : Bool × Unit → ℝ := x i + Pi.single (false, ()) δ
        have hx'0 : ∀ dg, 0 ≤ x' dg := fun ⟨d, ⟨⟩⟩ => by
          cases d
          · simp [x', Pi.add_apply]; linarith [(hz.2.2.2.2.2.1 i).1 (false, ())]
          · simp only [x', Pi.add_apply,
              Pi.single_eq_of_ne (show ((true, ()) : Bool × Unit) ≠ (false, ()) by decide), add_zero]
            exact (hz.2.2.2.2.2.1 i).1 (true, ())
        have hb0 : vd (pg pv) false x'
              + (∑ f : Unit, ((∑ j, ve pv j * (u f).1 j) + ∑ d ∈ inalienableEconomy.laterDates, val (blockD pv false) ((u f).2.1 d)) * h i f)
              + (∑ j : Unit, ve pv j * (0 : Unit → ℝ) j)
            ≤ vd (pg pv) false (inalienableEconomy.ω i) + ∑ j : Unit, inalienableEconomy.θ₀ i j * (ve pv j + vd (pg pv) false (y j)) := by
          have horig := (hz.2.2.2.2.2.1 i).2.2.2.1
          rw [hd0] at horig
          simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Pi.zero_apply,
            mul_zero, add_zero, hvd0] at horig ⊢
          have hx'f : x' (false, ()) = x i (false, ()) + δ := by simp [x']
          rw [hx'f, mul_add, mul_div_cancel₀ _ hp0_pos.ne']
          linarith
        have hbD : ∀ d, d ≠ false → vd (pg pv) d x'
            ≤ vd (pg pv) d (inalienableEconomy.ω i) + (∑ j : Unit, (0 : Unit → ℝ) j * vd (pg pv) d (y j))
              + ∑ f : Unit, ((∑ k, h k f) * inalienableEconomy.γ i f d * ((1 - inalienableEconomy.βe f (u f).2.2) * val (blockD pv d) (inalienableEconomy.Lhon f d))
                + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
                  + (val (blockD pv d) ((u f).2.1 d)
                    - (1 - inalienableEconomy.βe f (u f).2.2) * val (blockD pv d) (inalienableEconomy.Lhon f d)
                    - inalienableEconomy.αe f (u f).2.2 * val (blockD pv d) (inalienableEconomy.Lfal f d)))) := by
          intro d hd
          cases d
          · exact absurd rfl hd
          · have horig := (hz.2.2.2.2.2.1 i).2.2.2.2.1 true (by decide)
            have hx't : x' (true, ()) = x i (true, ()) := by simp [x']
            simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
              Pi.zero_apply, hvd1, hy0, mul_zero] at horig ⊢
            rwa [hx't]
        have hopt := (hz.2.2.2.2.2.1 i).2.2.2.2.2.1 x' (h i) 0 hx'0 (hz.2.2.2.2.2.1 i).2.1
          (fun _ => le_rfl) hb0 hbD
        exact absurd hopt (not_le.2 (logU_mono i (x i) (false, ()) δ hδ))
      -- Fund also chooses α = 0 when v > 0 and Y = {0}
      have huf := (hz.2.2.1 ()).1.1
      set α := (u ()).1 ()
      set r := (u ()).2.1 true ()
      set σ := (u ()).2.2
      have hsum : α + r = 2 := by
        have hs := huf.2.2.2.2.1; rw [hlater] at hs
        simpa [α, r, inalienableEconomy] using hs
      let uStar : FundPlan Unit Bool Unit := (fun _ => 0, fun d _ => if d then 2 else 0, 1)
      have huStar : uStar ∈ inalienableEconomy.fundFeas () pv := by
        refine ⟨fun _ => le_rfl, fun d _ => by cases d <;> simp [uStar], fun _ => rfl,
          ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => ?_, fun d hd => ?_⟩
        · rw [hlater]; simp [uStar, inalienableEconomy]
        · rw [hlater, Finset.mem_singleton] at hd; subst hd
          unfold OwnershipEconomy.icRes; rw [hret, hval1, hval1]
          change (1 - (1 : ℝ)) * (1 / 4 + 1 / 2) - 1 / 2 ≤ 0; norm_num
        · rw [hlater, Finset.mem_singleton] at hd; subst hd
          unfold OwnershipEconomy.resRes; rw [hret, hval1, hval1, hval1]
          change (1 / 4 : ℝ) + (1 - 1) * (1 / 4) - 2 ≤ 0; norm_num
      have hopt := (hz.2.2.1 ()).1.2 uStar huStar
      unfold OwnershipEconomy.fundObj at hopt
      rw [hret, hlater, hd0] at hopt
      simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1, hy0,
        Pi.zero_apply, max_self, mul_zero, zero_add, hval1, hval0] at hopt
      change (2 : ℝ) - (ve pv () * 0 + pg pv (false, ()) * 2) + ((1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))
        ≤ r - (ve pv () * α + pg pv (false, ()) * r) + ((1 - σ / 2) * (1 / 4) - (1 - σ) * (1 / 4)) at hopt
      have hα0 : 0 ≤ α := huf.1 ()
      have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
      have hαeq : α = 0 := by nlinarith
      have hcomp := hsm.2.2.2.1 ()
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hcomp
      have hαeq' : (u ()).1 () = 0 := hαeq
      rw [hs0 false, hs0 true, hαeq'] at hcomp
      linarith
    · exact hveq.symm
  have hp0 : pg pv (false, ()) = 1 := by linarith
  -- Bound false's total consumption ≤ 10 and true's date-0 ≤ 2, date-1 ≤ 20
  set r := (u ()).2.1 true ()
  set σ := (u ()).2.2
  have huf := (hz.2.2.1 ()).1.1
  have hr0 : 0 ≤ r := huf.2.1 true ()
  have hσ0 : 0 ≤ σ := huf.2.2.2.1.1
  have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
  have hhf0 : 0 ≤ h false () := (hz.2.2.2.2.2.1 false).2.1 ()
  have hht0 : 0 ≤ h true () := (hz.2.2.2.2.2.1 true).2.1 ()
  have hbf0 : x false (false, ()) + r * h false () ≤ 8 := by
    have hb := (hz.2.2.2.2.2.1 false).2.2.2.1
    rw [hd0] at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hlater, hvd0, hval0,
      hp0, hv0, hy0, Pi.zero_apply, one_mul, zero_mul, add_zero, zero_add] at hb
    change x false (false, ()) + r * h false () ≤ 8 + (1 / 2) * 0 at hb; linarith
  have hbf1 : x false (true, ()) ≤ 2 + r * h false () := by
    have hb := (hz.2.2.2.2.2.1 false).2.2.2.2.1 true (by decide)
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hvd1, hval1,
      hy0, Pi.zero_apply, mul_zero, add_zero, zero_add] at hb
    change x false (true, ()) ≤ 2 + ((∑ k : Bool, h k ()) * 0 * ((1 - σ / 2) * (1 / 4))
      + h false () * (r - (1 - σ / 2) * (1 / 4) - (1 - σ) * (1 / 4))) at hb
    nlinarith
  have hbt0 : x true (false, ()) ≤ 2 := by
    have hb := (hz.2.2.2.2.2.1 true).2.2.2.1
    rw [hd0] at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hlater, hvd0, hval0,
      hp0, hv0, hy0, Pi.zero_apply, one_mul, zero_mul, add_zero, zero_add] at hb
    change x true (false, ()) + r * h true () ≤ 2 + (1 / 2) * 0 at hb
    nlinarith
  have hR_le : (∑ i : Bool, h i ()) * r ≤ 10 := by
    have hc := hz.2.2.2.2.2.2.1 ()
    rw [hd0] at hc
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      hlater, hy0, Pi.zero_apply, add_zero] at hc
    have hx0f : 0 ≤ x false (false, ()) := (hz.2.2.2.2.2.1 false).1 (false, ())
    have hx0t : 0 ≤ x true (false, ()) := (hz.2.2.2.2.2.1 true).1 (false, ())
    change (x true (false, ()) + x false (false, ())) + (h true () + h false ()) * r ≤ 2 + 8 at hc
    rw [Fintype.sum_bool]; linarith
  have hxt1_le : x true (true, ()) ≤ 20 := by
    have hc := hz.2.2.2.2.2.2.2.2 true (by decide) ()
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      hy0, Pi.zero_apply, add_zero] at hc
    have hx1f : 0 ≤ x false (true, ()) := (hz.2.2.2.2.2.1 false).1 (true, ())
    rw [Fintype.sum_bool] at hR_le
    change x true (true, ()) + x false (true, ()) ≤ (8 + 2) + (h true () + h false ()) * r at hc
    linarith
  refine ⟨fun i ⟨d, _⟩ => by cases i <;> cases d <;> simp [inalienSwap],
    by simp only [Fintype.sum_bool]; change 8 + 2 = 2 + 8; norm_num,
    by simp only [Fintype.sum_bool]; change 1 + 9 = 8 + 2; norm_num, fun i => ?_⟩
  cases i
  · -- Household false: x₀ + x₁ ≤ 10 ⇒ U ≤ log 3 + 3 log 9 < log 3 + 3 log 10 = U (2, 9)
    have ht0 := uLog1_tangent (show (0 : ℝ) ≤ 2 by norm_num) ((hz.2.2.2.2.2.1 false).1 (false, ()))
    have ht1 := uLog1_tangent (show (0 : ℝ) ≤ 8 by norm_num) ((hz.2.2.2.2.2.1 false).1 (true, ()))
    have hlt9 : uLog1 8 < uLog1 9 := uLog1_strictMono (by norm_num)
    change uLog1 (x false (false, ())) + 3 * uLog1 (x false (true, ())) < uLog1 2 + 3 * uLog1 9
    linarith
  · -- Household true: x₀ ≤ 2, x₁ ≤ 20 ⇒ U ≤ 3 log 3 + log 21 < 3 log 9 + log 2 = U (8, 1)
    have hm0 : uLog1 (x true (false, ())) ≤ uLog1 2 := uLog1_strictMono.monotone hbt0
    have hm1 : uLog1 (x true (true, ())) ≤ uLog1 20 := uLog1_strictMono.monotone hxt1_le
    have hlog_cmp : 3 * Real.log 3 + Real.log 21 < 3 * Real.log 9 + Real.log 2 := by
      have h1 : 3 * Real.log 3 + Real.log 21 = Real.log (3 ^ 3 * 21) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      have h2 : 3 * Real.log 9 + Real.log 2 = Real.log (9 ^ 3 * 2) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      rw [h1, h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    change 3 * uLog1 (x true (false, ())) + uLog1 (x true (true, ())) < 3 * uLog1 8 + uLog1 1
    have hu2 : uLog1 2 = Real.log 3 := by rw [uLog1_eq_ite]; norm_num
    have hu20 : uLog1 20 = Real.log 21 := by rw [uLog1_eq_ite]; norm_num
    have hu8 : uLog1 8 = Real.log 9 := by rw [uLog1_eq_ite]; norm_num
    have hu1 : uLog1 1 = Real.log 2 := by rw [uLog1_eq_ite]; norm_num
    linarith

/-! ### Part 6: Failure counterexample 2 — incomplete state span -/

/-- Utility on `Fin 3` dates: `false` values state `1` 4×; `true` values state `2` 4×. -/
def spanU (i : Bool) (x : Fin 3 × Unit → ℝ) : ℝ :=
  if i then x (0, ()) + x (1, ()) + 4 * x (2, ())
  else x (0, ()) + 4 * x (1, ()) + x (2, ())

theorem spanU_cont (i : Bool) : Continuous (spanU i) := by
  cases i
  · change Continuous (fun x : Fin 3 × Unit → ℝ => x (0, ()) + 4 * x (1, ()) + x (2, ()))
    fun_prop
  · change Continuous (fun x : Fin 3 × Unit → ℝ => x (0, ()) + x (1, ()) + 4 * x (2, ()))
    fun_prop

theorem spanU_qc (i : Bool) : QuasiconcaveOn ℝ Set.univ (spanU i) := by
  refine ConcaveOn.quasiconcaveOn ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  cases i
  · simp only [spanU, Bool.false_eq_true, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [spanU, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Symmetric single-enterprise technology paying identical output `(0, t, t)` (`t ∈ [0, 2]`)
across the two operating states `1` and `2`. -/
def symY : Set (Fin 3 × Unit → ℝ) :=
  {y | y (0, ()) = 0 ∧ 0 ≤ y (1, ()) ∧ y (1, ()) ≤ 2 ∧ y (2, ()) = y (1, ())}

theorem symY_compact : IsCompact symY := by
  have hsub : symY ⊆ Set.pi Set.univ (fun _ : Fin 3 × Unit => Set.Icc (0 : ℝ) 2) := by
    intro y hy ⟨d, ⟨⟩⟩ _
    fin_cases d <;> dsimp only
    · change y (0, ()) ∈ Set.Icc 0 2; rw [hy.1]; exact ⟨le_rfl, by norm_num⟩
    · exact ⟨hy.2.1, hy.2.2.1⟩
    · change y (2, ()) ∈ Set.Icc 0 2; rw [hy.2.2.2]; exact ⟨hy.2.1, hy.2.2.1⟩
  have hcl : IsClosed symY :=
    (isClosed_eq (continuous_apply (0, ())) continuous_const).inter
      ((isClosed_le continuous_const (continuous_apply (1, ()))).inter
        ((isClosed_le (continuous_apply (1, ())) continuous_const).inter
          (isClosed_eq (continuous_apply (2, ())) (continuous_apply (1, ())))))
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hcl hsub

theorem symY_convex : Convex ℝ symY := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [symY, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by rw [hy₁.1, hy₂.1]; ring, add_nonneg (mul_nonneg ha hy₁.2.1) (mul_nonneg hb hy₂.2.1),
    by nlinarith [hy₁.2.2.1, hy₂.2.2.1], by rw [hy₁.2.2.2, hy₂.2.2.2]⟩

/-- **Incomplete-span economy:** 3 dates (`0` + operating states `1, 2`), 1 enterprise paying
identical output in states `1` and `2`, and households with opposing state preferences and
endowments `(1, 1, 9)` vs `(1, 9, 1)`. -/
def incompleteSpanEconomy : OwnershipEconomy Bool Unit Unit (Fin 3) Unit where
  d₀ := 0
  U := spanU
  U_cont := spanU_cont
  U_qc := spanU_qc
  ω := fun i s => if i then (if s.1 = 1 then 9 else 1) else (if s.1 = 2 then 9 else 1)
  ω_pos := fun i ⟨d, _⟩ => by cases i <;> fin_cases d <;> norm_num
  θ₀ := fun _ _ => 1 / 2
  θ₀_pos := fun _ _ => by norm_num
  θ₀_sum := fun _ => by simp only [Fintype.sum_bool]; norm_num
  Y := fun _ => symY
  Y_compact := fun _ => symY_compact
  Y_convex := fun _ => symY_convex
  Y_zero := fun _ => ⟨rfl, le_rfl, by norm_num, rfl⟩
  c₀ := fun _ _ => 0
  Y_call₀ := fun _ y hy _ => by rw [hy.1]; norm_num
  funded₀ := fun i _ => by cases i <;> norm_num
  Y_op := fun _ y hy d hd => ⟨y, hy, fun _ _ => rfl, fun ⟨⟩ => by
    fin_cases d <;> dsimp only
    · exact absurd rfl hd
    · exact hy.2.1
    · change 0 ≤ y (2, ()); rw [hy.2.2.2]; exact hy.2.1⟩
  K := fun _ => 3
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ h => by simp only [smul_eq_mul]; linarith⟩
  βe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 4
  Lfal := fun _ _ _ => 1 / 4
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Fin 3 => d ≠ 0) = {1, 2} := by decide
    rw [hfilt]; norm_num
  γ := fun _ _ _ => 1 / 2
  γ_nonneg := fun _ _ _ => by norm_num
  γ_sum := fun _ _ => by simp only [Fintype.sum_bool]; norm_num
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

/-- Feasible allocation using `y' = (0, 2, 2)` and zero storage:
`false ↦ (1, 12, 0)` (utility `49`), `true ↦ (1, 0, 12)` (utility `49`). -/
def spanSwap (i : Bool) : Fin 3 × Unit → ℝ :=
  fun s => if i then (if s.1 = 0 then 1 else if s.1 = 2 then 12 else 0)
    else (if s.1 = 0 then 1 else if s.1 = 1 then 12 else 0)

def spanYFull : Unit → Fin 3 × Unit → ℝ :=
  fun _ s => if s.1 = 0 then 0 else 2

/-- **Failure counterexample 2 (incomplete state span):** with two operating states (`1, 2`) and
only one symmetric enterprise, every liquid equilibrium of `incompleteSpanEconomy` gives both
households utility `≤ 32`, strictly Pareto-dominated by `spanSwap` which achieves `(49, 49)`. -/
theorem incomplete_span_inefficient
    (z : LiqEqTuple Bool Unit Unit (Fin 3) Unit) (hz : IsLiquidEq incompleteSpanEconomy z) :
    (∀ j, spanYFull j ∈ incompleteSpanEconomy.Y j) ∧
    (∀ i dg, 0 ≤ spanSwap i dg) ∧
    (∀ d : Fin 3, ∑ i : Bool, spanSwap i (d, ())
      = (∑ i : Bool, incompleteSpanEconomy.ω i (d, ())) + ∑ j : Unit, spanYFull j (d, ())) ∧
    (∀ i : Bool, incompleteSpanEconomy.U i (z.2.1 i) < incompleteSpanEconomy.U i (spanSwap i)) := by
  rcases z with ⟨pv, x, h, s, y, u⟩
  dsimp only at hz ⊢
  have hpv : pv ∈ PFin (Fin 3) Unit Unit 0 := hz.1
  have hd0 : incompleteSpanEconomy.d₀ = 0 := rfl
  have hret : retrFin incompleteSpanEconomy.d₀ pv = pv := retrFin_fix 0 pv hpv
  have hlater : incompleteSpanEconomy.laterDates = {1, 2} := by decide
  have hy_mem : y () ∈ symY := (hz.2.1 ()).1
  have hp1_raw : pv (Sum.inl (1, ())) = 1 := by
    have h1 := (hpv.2 1 (by decide)).2; simpa [blockD] using h1
  have hp2_raw : pv (Sum.inl (2, ())) = 1 := by
    have h1 := (hpv.2 2 (by decide)).2; simpa [blockD] using h1
  have hvd1 : ∀ a : Fin 3 × Unit → ℝ, vd (pg pv) 1 a = a (1, ()) := fun a => by simp [vd, pg, hp1_raw]
  have hvd2 : ∀ a : Fin 3 × Unit → ℝ, vd (pg pv) 2 a = a (2, ()) := fun a => by simp [vd, pg, hp2_raw]
  have hval1 : ∀ a : Unit → ℝ, val (blockD pv 1) a = a () := fun a => by simp [val, blockD, hp1_raw]
  have hval2 : ∀ a : Unit → ℝ, val (blockD pv 2) a = a () := fun a => by simp [val, blockD, hp2_raw]
  set H : ℝ := h true () + h false ()
  set r₁ : ℝ := (u ()).2.1 1 ()
  set r₂ : ℝ := (u ()).2.1 2 ()
  set R₁ : ℝ := H * r₁
  set R₂ : ℝ := H * r₂
  have hhf0 : 0 ≤ h false () := (hz.2.2.2.2.2.1 false).2.1 ()
  have hht0 : 0 ≤ h true () := (hz.2.2.2.2.2.1 true).2.1 ()
  have hH0 : 0 ≤ H := by linarith
  have hr10 : 0 ≤ r₁ := (hz.2.2.1 ()).1.1.2.1 1 ()
  have hr20 : 0 ≤ r₂ := (hz.2.2.1 ()).1.1.2.1 2 ()
  have hR10 : 0 ≤ R₁ := mul_nonneg hH0 hr10
  have hR20 : 0 ≤ R₂ := mul_nonneg hH0 hr20
  have hα0 : 0 ≤ (u ()).1 () := (hz.2.2.1 ()).1.1.1 ()
  have hσ0 : 0 ≤ (u ()).2.2 := (hz.2.2.1 ()).1.1.2.2.2.1.1
  have hσ1 : (u ()).2.2 ≤ 1 := (hz.2.2.1 ()).1.1.2.2.2.1.2
  have hown : s true () + s false () + H * (u ()).1 () ≤ 1 := by
    have hc := hz.2.2.2.2.2.2.2.1 ()
    simpa [Fintype.sum_bool, H] using hc
  have hc0 : x true (0, ()) + x false (0, ()) + R₁ + R₂ ≤ 2 := by
    have hc := hz.2.2.2.2.2.2.1 ()
    rw [hd0] at hc
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      hlater, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide), hy_mem.1, add_zero] at hc
    change x true (0, ()) + x false (0, ()) + (H * r₁ + H * r₂) ≤ 1 + 1 at hc
    linarith
  have hc1 : x true (1, ()) + x false (1, ()) ≤ 12 + R₁ := by
    have hc := hz.2.2.2.2.2.2.2.2 1 (by decide) ()
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hc
    change x true (1, ()) + x false (1, ()) ≤ (9 + 1) + y () (1, ()) + H * r₁ at hc
    linarith [hy_mem.2.2.1]
  have hc2 : x true (2, ()) + x false (2, ()) ≤ 12 + R₂ := by
    have hc := hz.2.2.2.2.2.2.2.2 2 (by decide) ()
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hc
    change x true (2, ()) + x false (2, ()) ≤ (1 + 9) + y () (2, ()) + H * r₂ at hc
    linarith [hy_mem.2.2.1, hy_mem.2.2.2]
  have hres1 : (1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4) ≤ r₁ := by
    have hrr := (hz.2.2.1 ()).1.1.2.2.2.2.2.2 1 (by rw [hlater]; simp)
    unfold OwnershipEconomy.resRes at hrr
    rw [hret, hval1, hval1, hval1] at hrr
    change (1 / 4 : ℝ) + (1 - (u ()).2.2) * (1 / 4) - r₁ ≤ 0 at hrr
    linarith only [hrr, hσ0]
  have hres2 : (1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4) ≤ r₂ := by
    have hrr := (hz.2.2.1 ()).1.1.2.2.2.2.2.2 2 (by rw [hlater]; simp)
    unfold OwnershipEconomy.resRes at hrr
    rw [hret, hval2, hval2, hval2] at hrr
    change (1 / 4 : ℝ) + (1 - (u ()).2.2) * (1 / 4) - r₂ ≤ 0 at hrr
    linarith only [hrr, hσ0]
  have hhon_nn : 0 ≤ (1 - (u ()).2.2 / 2) * (1 / 4) := by linarith only [hσ1]
  have hfal_nn : 0 ≤ (1 - (u ()).2.2) * (1 / 4) := by linarith only [hσ1]
  have hxf1 : x false (1, ()) ≤ 3 + R₁ := by
    have hb := (hz.2.2.2.2.2.1 false).2.2.2.2.1 1 (by decide)
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
      hvd1, hval1] at hb
    change x false (1, ()) ≤ 1 + s false () * y () (1, ())
      + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
        + h false () * ((u ()).1 () * y () (1, ())
          + (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)))) at hb
    have hsf_own : (s false () + h false () * (u ()).1 ()) * y () (1, ()) ≤ 2 := by
      have h1 : s false () + h false () * (u ()).1 () ≤ 1 := by
        have hst0 : 0 ≤ s true () := (hz.2.2.2.2.2.1 true).2.2.1 ()
        have hmul : h false () * (u ()).1 () ≤ H * (u ()).1 () :=
          mul_le_mul_of_nonneg_right (by linarith only [hht0] : h false () ≤ H) hα0
        linarith only [hown, hst0, hmul]
      nlinarith only [h1, hy_mem.2.1, hy_mem.2.2.1]
    have hrem_nn : 0 ≤ r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4) := by
      linarith only [hres1]
    have hhf_le : h false () ≤ H := by linarith only [hht0]
    have hres_bnd : H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
        + h false () * (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) ≤ R₁ := by
      have h1 : h false () * (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))
          ≤ H * (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) :=
        mul_le_mul_of_nonneg_right hhf_le hrem_nn
      have h2 : H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
          ≤ H * ((1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4)) := by
        nlinarith only [hH0, hhon_nn, hfal_nn]
      have hsum : H * ((1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4))
          + H * (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) = R₁ := by
        dsimp only [R₁]; ring
      linarith only [h1, h2, hsum]
    have hring : 1 + s false () * y () (1, ())
          + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
            + h false () * ((u ()).1 () * y () (1, ())
              + (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))))
        = 1 + (s false () + h false () * (u ()).1 ()) * y () (1, ())
          + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
            + h false () * (r₁ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))) := by ring
    linarith only [hb, hring, hsf_own, hres_bnd]
  have hxt2 : x true (2, ()) ≤ 3 + R₂ := by
    have hb := (hz.2.2.2.2.2.1 true).2.2.2.2.1 2 (by decide)
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
      hvd2, hval2] at hb
    change x true (2, ()) ≤ 1 + s true () * y () (2, ())
      + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
        + h true () * ((u ()).1 () * y () (2, ())
          + (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)))) at hb
    have hst_own : (s true () + h true () * (u ()).1 ()) * y () (2, ()) ≤ 2 := by
      have h1 : s true () + h true () * (u ()).1 () ≤ 1 := by
        have hsf0 : 0 ≤ s false () := (hz.2.2.2.2.2.1 false).2.2.1 ()
        have hmul : h true () * (u ()).1 () ≤ H * (u ()).1 () :=
          mul_le_mul_of_nonneg_right (by linarith only [hhf0] : h true () ≤ H) hα0
        linarith only [hown, hsf0, hmul]
      rw [hy_mem.2.2.2]
      nlinarith only [h1, hy_mem.2.1, hy_mem.2.2.1]
    have hrem_nn : 0 ≤ r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4) := by
      linarith only [hres2]
    have hht_le : h true () ≤ H := by linarith only [hhf0]
    have hres_bnd : H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
        + h true () * (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) ≤ R₂ := by
      have h1 : h true () * (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))
          ≤ H * (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) :=
        mul_le_mul_of_nonneg_right hht_le hrem_nn
      have h2 : H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
          ≤ H * ((1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4)) := by
        nlinarith only [hH0, hhon_nn, hfal_nn]
      have hsum : H * ((1 - (u ()).2.2 / 2) * (1 / 4) + (1 - (u ()).2.2) * (1 / 4))
          + H * (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4)) = R₂ := by
        dsimp only [R₂]; ring
      linarith only [h1, h2, hsum]
    have hring : 1 + s true () * y () (2, ())
          + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
            + h true () * ((u ()).1 () * y () (2, ())
              + (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))))
        = 1 + (s true () + h true () * (u ()).1 ()) * y () (2, ())
          + (H * (1 / 2) * ((1 - (u ()).2.2 / 2) * (1 / 4))
            + h true () * (r₂ - (1 - (u ()).2.2 / 2) * (1 / 4) - (1 - (u ()).2.2) * (1 / 4))) := by ring
    linarith only [hb, hring, hst_own, hres_bnd]
  refine ⟨fun ⟨⟩ => by simp [incompleteSpanEconomy, symY, spanYFull],
    fun i ⟨d, _⟩ => by cases i <;> fin_cases d <;> simp [spanSwap],
    fun d => by
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
      fin_cases d
      · change (1 + 1 : ℝ) = (1 + 1) + 0; norm_num
      · change (0 + 12 : ℝ) = (9 + 1) + 2; norm_num
      · change (12 + 0 : ℝ) = (1 + 9) + 2; norm_num,
    fun i => ?_⟩
  have hx0f : 0 ≤ x false (0, ()) := (hz.2.2.2.2.2.1 false).1 (0, ())
  have hx0t : 0 ≤ x true (0, ()) := (hz.2.2.2.2.2.1 true).1 (0, ())
  have hx1f : 0 ≤ x false (1, ()) := (hz.2.2.2.2.2.1 false).1 (1, ())
  have hx1t : 0 ≤ x true (1, ()) := (hz.2.2.2.2.2.1 true).1 (1, ())
  have hx2f : 0 ≤ x false (2, ()) := (hz.2.2.2.2.2.1 false).1 (2, ())
  have hx2t : 0 ≤ x true (2, ()) := (hz.2.2.2.2.2.1 true).1 (2, ())
  cases i
  · change x false (0, ()) + 4 * x false (1, ()) + x false (2, ()) < 1 + 4 * 12 + 0
    linarith only [hc0, hc2, hxf1, hx0f, hx0t, hx2t, hR20]
  · change x true (0, ()) + x true (1, ()) + 4 * x true (2, ()) < 1 + 0 + 4 * 12
    linarith only [hc0, hc1, hxt2, hx0f, hx0t, hx1f, hR10]

end ConcreteWitnessAndLimits

end OwnershipLiquidityEfficiency

#print axioms OwnershipLiquidityEfficiency.liquid_bounded
#print axioms OwnershipLiquidityEfficiency.liquid_ownership_equilibrium
#print axioms OwnershipLiquidityEfficiency.liquid_individually_rational
#print axioms OwnershipLiquidityEfficiency.liquid_strict_monotone_clearing
#print axioms OwnershipLiquidityEfficiency.liquid_ownership_pareto_efficient
#print axioms OwnershipLiquidityEfficiency.capitalized_liquid_efficient_witness
#print axioms OwnershipLiquidityEfficiency.inalienable_income_inefficient
#print axioms OwnershipLiquidityEfficiency.incomplete_span_inefficient

