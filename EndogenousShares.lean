import SequentialEconomy

/-!
# Stage 846: ownership earned by voluntary contributions, inside the sequential equilibrium (draft)

Stage 841 placed the constitution inside the sequential economy of Stage 840, but ownership shares were fixed and
capital calls were paid pro rata. Here shares are determined in equilibrium.

(a) **Endogenous shares (`share_equilibrium`).** Shares are given by a continuous rule `φ p y` of prices and plans
    (non-negative, summing to one for every enterprise). If every household's endowment covers all capital calls,
    `∑ j, c j s < ω i s`, there is a sequential equilibrium at which the shares are `φ p y` evaluated at the
    equilibrium itself. Enterprises maximise value, households are optimal date by date, every market clears at
    every date, and every owner is solvent at every date.

(b) **The return as a function of the fund's value (`Rf`).** Let `S` be a continuous, non-decreasing total
    contribution schedule with `S 1 > 0`. For every value `n ≥ 0` there is exactly one return `R ≥ 1` with
    `(R − 1) S(R) = n`, and it depends continuously on `n` (`Rf_eq`, `Rf_ge_one`, `Rf_cont`, `Rf_unique`).

(c) **Voluntary contributions (`voluntary_equilibrium`).** Household `i` is willing to contribute `s j i R` to
    enterprise `j` at return `R`, and `S_j = ∑ i, s j i`. Ownership is earned by contributing:
    `θ_ij = s j i R_j / S_j R_j`, where `R_j` is the return that the enterprise's equilibrium value `n_j` pays on the
    contributions. There is a sequential equilibrium at which, jointly with prices, production and consumption:
    * `n_j ≥ 0`, `R_j ≥ 1` and `(R_j − 1) S_j(R_j) = n_j`: the 832 equation with the voluntary schedule;
    * each household's dividend is the return on its own contribution, `θ_ij n_j = (R_j − 1) s j i R_j`;
    * if the capital the enterprise needs, `C`, is at most what is volunteered, `C ≤ S_j(R_j)`, then every
      member's share of it is at most what that member volunteered, `θ_ij C ≤ s j i R_j`.

Supplied: the contribution schedules `s` (Stages 819 and 827 derive them from a saving problem, not from the
household's utility in this economy), and that each household's endowment can cover every capital call.
Not claimed: that the capital needed is at most what is volunteered (it is a condition, stated); uniqueness;
efficiency.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy

namespace EndogenousShares

/-! ### The return as a continuous function of the fund's value -/

section Inverse

/-- `(R − 1) S(R)`, extended below `R = 1` by `(R − 1) S(1)`. -/
def g (S : ℝ → ℝ) (R : ℝ) : ℝ := (R - 1) * S (max R 1)

theorem g_strictMono {S : ℝ → ℝ} (hS : Monotone S) (h1 : 0 < S 1) : StrictMono (g S) := by
  intro R R' hRR'
  unfold g
  by_cases hR' : R' ≤ 1
  · have hR : R ≤ 1 := hRR'.le.trans hR'
    rw [max_eq_right hR, max_eq_right hR']
    exact mul_lt_mul_of_pos_right (by linarith) h1
  · push_neg at hR'
    have hpos : 0 < S (max R' 1) := lt_of_lt_of_le h1 (hS (le_max_right _ _))
    have h2 : 0 < (R' - 1) * S (max R' 1) := mul_pos (by linarith) hpos
    by_cases hR : R ≤ 1
    · rw [max_eq_right hR]
      have : (R - 1) * S 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
      linarith
    · push_neg at hR
      have hm : S (max R 1) ≤ S (max R' 1) := hS (max_le_max hRR'.le le_rfl)
      have hpR : 0 < S (max R 1) := lt_of_lt_of_le h1 (hS (le_max_right _ _))
      calc (R - 1) * S (max R 1) ≤ (R - 1) * S (max R' 1) :=
            mul_le_mul_of_nonneg_left hm (by linarith)
        _ < (R' - 1) * S (max R' 1) := mul_lt_mul_of_pos_right (by linarith) hpos

theorem g_cont {S : ℝ → ℝ} (hS : Continuous S) : Continuous (g S) :=
  (continuous_id.sub continuous_const).mul (hS.comp (continuous_id.max continuous_const))

theorem g_surj {S : ℝ → ℝ} (hSc : Continuous S) (hS : Monotone S) (h1 : 0 < S 1) :
    Function.Surjective (g S) := by
  refine (g_cont hSc).surjective ?_ ?_
  · have hlin : Tendsto (fun R : ℝ => (R - 1) * S 1) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) (by simpa [sub_eq_add_neg] using tendsto_id)).atTop_mul_const h1
        |>.congr (fun R => by ring)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    unfold g
    exact mul_le_mul_of_nonneg_left (hS (le_max_right _ _)) (by linarith)
  · have hlin : Tendsto (fun R : ℝ => (R - 1) * S 1) atBot atBot :=
      (tendsto_atBot_add_const_right _ (-1) (by simpa [sub_eq_add_neg] using tendsto_id)).atBot_mul_const h1
        |>.congr (fun R => by ring)
    refine hlin.congr' ?_
    filter_upwards [eventually_le_atBot (1 : ℝ)] with R hR
    unfold g
    rw [max_eq_right hR]

variable {S : ℝ → ℝ} (hSc : Continuous S) (hS : Monotone S) (h1 : 0 < S 1)

/-- The return at which the contributions `S` earn exactly `n`. -/
def Rf : ℝ → ℝ := (StrictMono.orderIsoOfSurjective (g S) (g_strictMono hS h1) (g_surj hSc hS h1)).symm

include hSc hS h1 in
theorem Rf_cont : Continuous (Rf hSc hS h1) := OrderIso.continuous _

include hSc hS h1 in
theorem g_Rf (n : ℝ) : g S (Rf hSc hS h1 n) = n :=
  (StrictMono.orderIsoOfSurjective (g S) (g_strictMono hS h1) (g_surj hSc hS h1)).apply_symm_apply n

include hSc hS h1 in
theorem Rf_ge_one {n : ℝ} (hn : 0 ≤ n) : 1 ≤ Rf hSc hS h1 n := by
  by_contra hlt
  push_neg at hlt
  have h := g_Rf hSc hS h1 n
  unfold g at h
  rw [max_eq_right hlt.le] at h
  have : (Rf hSc hS h1 n - 1) * S 1 < 0 := mul_neg_of_neg_of_pos (by linarith) h1
  linarith

include hSc hS h1 in
/-- **The 832 equation with a voluntary schedule.** -/
theorem Rf_eq {n : ℝ} (hn : 0 ≤ n) :
    (Rf hSc hS h1 n - 1) * S (Rf hSc hS h1 n) = n := by
  have h := g_Rf hSc hS h1 n
  unfold g at h
  rwa [max_eq_left (Rf_ge_one hSc hS h1 hn)] at h

include hS h1 in
/-- Only one return `R ≥ 1` satisfies `(R − 1) S(R) = n`. -/
theorem Rf_unique {R R' n : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (h : (R - 1) * S R = n)
    (h' : (R' - 1) * S R' = n) : R = R' := by
  have e1 : g S R = n := by unfold g; rwa [max_eq_left hR]
  have e2 : g S R' = n := by unfold g; rwa [max_eq_left hR']
  exact (g_strictMono hS h1).injective (e1.trans e2.symm)

end Inverse

/-! ### A sequential economy with shares set in equilibrium -/

/-- A sequential economy whose shares are given by a rule `φ p y` of prices and plans. -/
structure ShareEconomy (I J D G : Type*) [Fintype I] [Fintype J] [Fintype D] [Fintype G]
    extends SeqEconomy I J D G where
  φ : (D × G → ℝ) → (J → D × G → ℝ) → I → J → ℝ
  φ_cont : Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => φ z.1 z.2)
  φ_nonneg : ∀ p y i j, 0 ≤ φ p y i j
  φ_sum : ∀ p y j, ∑ i, φ p y i j = 1
  fundedAll : ∀ i s, ∑ j, c j s < ω i s

namespace ShareEconomy

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D]
  [Nonempty G] [DecidableEq D] [DecidableEq G] (E : ShareEconomy I J D G)

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
theorem c_nonneg (j : J) (s : D × G) : 0 ≤ E.c j s := by
  have h := E.Y_call j 0 (E.Y_zero j) s
  simp only [Pi.zero_apply, neg_nonpos] at h
  exact h

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
theorem φ_le_one (p : D × G → ℝ) (y : J → D × G → ℝ) (i : I) (j : J) : E.φ p y i j ≤ 1 := by
  rw [← E.φ_sum p y j]
  exact Finset.single_le_sum (f := fun k => E.φ p y k j) (fun k _ => E.φ_nonneg p y k j)
    (Finset.mem_univ i)

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
theorem funded_at (p : D × G → ℝ) (y : J → D × G → ℝ) (i : I) (s : D × G) :
    ∑ j, E.φ p y i j * E.c j s < E.ω i s :=
  lt_of_le_of_lt (Finset.sum_le_sum (fun j _ =>
    mul_le_of_le_one_left (E.c_nonneg j s) (E.φ_le_one p y i j))) (E.fundedAll i s)

/-- The sequential economy of Stage 840 with the shares frozen at `φ p y`. -/
def at_ (p : D × G → ℝ) (y : J → D × G → ℝ) : SeqEconomy I J D G :=
  { E.toSeqEconomy with θ := E.φ p y, θ_nonneg := E.φ_nonneg p y, θ_sum := E.φ_sum p y,
    funded := E.funded_at p y }

/-- Shares at the (retracted) state `z`. -/
def sh (z : (D × G → ℝ) × (J → D × G → ℝ)) : I → J → ℝ :=
  E.φ (retrP z.1) (fun j => SeqEconomy.cl (E.c j) (z.2 j))

/-- Wealth at date `d`, with shares set by the rule. -/
def W (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) (d : D) : ℝ :=
  vd (retrP z.1) d (E.ω i) + ∑ j, E.sh z i j * vd (retrP z.1) d (SeqEconomy.cl (E.c j) (z.2 j))

omit [Nonempty D] [DecidableEq D] [DecidableEq G] in
theorem W_continuous (i : I) (d : D) :
    Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => E.W i z d) := by
  have hr : Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => retrP z.1) :=
    retrP_continuous.comp continuous_fst
  have hcl : ∀ j, Continuous
      (fun z : (D × G → ℝ) × (J → D × G → ℝ) => SeqEconomy.cl (E.c j) (z.2 j)) := fun j =>
    continuous_pi (fun s => ((continuous_apply s).comp
      ((continuous_apply j).comp continuous_snd)).max continuous_const)
  have hsh : ∀ j, Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) => E.sh z i j) := fun j =>
    (continuous_apply j).comp ((continuous_apply i).comp
      (E.φ_cont.comp (hr.prodMk (continuous_pi hcl))))
  exact ((vd_continuous d).comp (hr.prodMk continuous_const)).add
    (continuous_finsetSum _ (fun j _ => (hsh j).mul
      ((vd_continuous d).comp (hr.prodMk (hcl j)))))

omit [Nonempty D] [DecidableEq D] [DecidableEq G] [Nonempty G] in
theorem W_pos (i : I) (z : (D × G → ℝ) × (J → D × G → ℝ)) (d : D) : 0 < E.W i z d :=
  (E.at_ (retrP z.1) (fun j => SeqEconomy.cl (E.c j) (z.2 j))).date_wealth_pos i (retrP z.1)
    (retrP_mem _) z.2 d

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
  have hpos : ∀ z' d, 0 < E.W i z' d := fun z' d => E.W_pos i z' d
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
    exact (E.W_pos i z d).le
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

/-- **Equilibrium with shares set by the rule, consumption bounded by `M`.** -/
theorem share_bounded :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s ∧ x i s ≤ E.M) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s ∧ x' s ≤ E.M) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) →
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
  have hcl : ∀ j, SeqEconomy.cl (E.c j) (a.2 j) = a.2 j :=
    fun j => SeqEconomy.cl_eq _ _ (E.Y_call j _ (hyY j))
  have hclf : (fun j => SeqEconomy.cl (E.c j) (a.2 j)) = a.2 := funext hcl
  have hWp : ∀ i d, E.W i (p, a.2) d
      = vd p d (E.ω i) + ∑ j, E.φ p a.2 i j * vd p d (a.2 j) := by
    intro i d
    show vd (retrP p) d (E.ω i) + ∑ j, E.φ (retrP p) (fun j => SeqEconomy.cl (E.c j) (a.2 j)) i j
      * vd (retrP p) d (SeqEconomy.cl (E.c j) (a.2 j)) = _
    rw [hr, hclf]
  have hbud : ∀ i d, vd p d (a.1 i) ≤ vd p d (E.ω i) + ∑ j, E.φ p a.2 i j * vd p d (a.2 j) := by
    intro i d
    have h := (hx i).1.2 d
    rw [hWp] at h
    have e : retrP (p, a.2).1 = p := hr
    rwa [e] at h
  have hwal : ∀ d, vd p d (E.net a) ≤ 0 := by
    intro d
    have e : vd p d (E.net a)
        = ∑ i, vd p d (a.1 i) - ∑ i, vd p d (E.ω i) - ∑ j, vd p d (a.2 j) := by
      show vd p d (∑ i, a.1 i - ∑ i, E.ω i - ∑ j, a.2 j) = _
      rw [vd_sub, vd_sub, vd_sum, vd_sum, vd_sum]
    have hsum : ∑ i, vd p d (a.1 i)
        ≤ ∑ i, (vd p d (E.ω i) + ∑ j, E.φ p a.2 i j * vd p d (a.2 j)) :=
      Finset.sum_le_sum (fun i _ => hbud i d)
    rw [Finset.sum_add_distrib, (E.at_ p a.2).share_sum (fun j => vd p d (a.2 j))] at hsum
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

/-- If the consumption bound exceeds everything attainable, it does not bind. -/
theorem share_unbounded
    (hM : ∀ y : J → D × G → ℝ, (∀ j, y j ∈ E.Y j) →
      ∀ s, ∑ i, E.ω i s + ∑ j, y j s + 1 ≤ E.M)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := E.share_bounded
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
    (fun d => SeqEconomy.date_budget_lin p d (x i) x' _ t ((hx i).2.1 d) (hx'b d) ht0.le ht1.le)
  exact absurd hz (not_le.2 (hss i (x i) x' hlt t ht0 ht1))

/-- **Sequential equilibrium with shares determined in equilibrium.** The shares are the rule
evaluated at the equilibrium prices and plans; every owner is solvent at every date. -/
theorem share_equilibrium
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s) ∧
      ∀ i d, 0 < vd p d (E.ω i) + ∑ j, E.φ p y i j * vd p d (y j) := by
  obtain ⟨M', hM'0, hM'⟩ := E.toEconomy.exists_bound
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ :=
    ShareEconomy.share_unbounded { E with M := M', M_nonneg := hM'0 } hM' hss
  exact ⟨p, hp, x, y, hy, hx, hf, fun i d =>
    (E.at_ p y).owner_solvent_each_date p hp y (fun j => (hy j).1) i d⟩

end ShareEconomy

/-! ### Ownership earned by voluntary contributions -/

section Voluntary
variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D]
  [Nonempty G] [DecidableEq D] [DecidableEq G]

/-- Total contributions to enterprise `j` at return `R`. -/
def Stot (s : J → I → ℝ → ℝ) (j : J) (R : ℝ) : ℝ := ∑ i, s j i R

variable (E : SeqEconomy I J D G) (s : J → I → ℝ → ℝ)
  (hsc : ∀ j i, Continuous (s j i)) (hs0 : ∀ j i R, 0 ≤ s j i R)
  (hmono : ∀ j, Monotone (Stot s j)) (hS1 : ∀ j, 0 < Stot s j 1)
  (hfund : ∀ i x, ∑ j, E.c j x < E.ω i x)

omit [Fintype J] in
include hsc in
theorem Stot_cont (j : J) : Continuous (Stot s j) := continuous_finsetSum _ (fun i _ => hsc j i)

/-- The return that enterprise `j`'s value `max n 0` pays on the voluntary contributions. -/
def Rj (j : J) (n : ℝ) : ℝ := Rf (Stot_cont s hsc j) (hmono j) (hS1 j) (max n 0)

omit [Fintype J] in
theorem Rj_ge_one (j : J) (n : ℝ) : 1 ≤ Rj s hsc hmono hS1 j n :=
  Rf_ge_one _ _ _ (le_max_right _ _)

omit [Fintype J] in
theorem Stot_Rj_pos (j : J) (n : ℝ) : 0 < Stot s j (Rj s hsc hmono hS1 j n) :=
  lt_of_lt_of_le (hS1 j) (hmono j (Rj_ge_one s hsc hmono hS1 j n))

/-- Ownership earned by contributing: share = own contribution / total contributions. -/
def volShare (p : D × G → ℝ) (y : J → D × G → ℝ) (i : I) (j : J) : ℝ :=
  s j i (Rj s hsc hmono hS1 j (val p (y j))) / Stot s j (Rj s hsc hmono hS1 j (val p (y j)))

/-- The voluntary-contribution economy. -/
def volEconomy : ShareEconomy I J D G :=
  { E with
    φ := volShare s hsc hmono hS1
    φ_cont := by
      refine continuous_pi (fun i => continuous_pi (fun j => ?_))
      have hR : Continuous (fun z : (D × G → ℝ) × (J → D × G → ℝ) =>
          Rj s hsc hmono hS1 j (val z.1 (z.2 j))) :=
        (Rf_cont _ _ _).comp ((continuous_finsetSum _ (fun x _ =>
          ((continuous_apply x).comp continuous_fst).mul
            ((continuous_apply x).comp ((continuous_apply j).comp continuous_snd)))).max
          continuous_const)
      exact ((hsc j i).comp hR).div ((Stot_cont s hsc j).comp hR)
        (fun z => (Stot_Rj_pos s hsc hmono hS1 j _).ne')
    φ_nonneg := fun p y i j => div_nonneg (hs0 j i _) (Stot_Rj_pos s hsc hmono hS1 j _).le
    φ_sum := fun p y j => by
      unfold volShare
      rw [← Finset.sum_div]
      exact div_self (Stot_Rj_pos s hsc hmono hS1 j _).ne'
    fundedAll := hfund }

include hs0 hfund in
/-- **Voluntary contributions inside the sequential equilibrium.** -/
theorem voluntary_equilibrium
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ, ∃ R : J → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ t, 0 ≤ x i t) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i)
          + ∑ j, volShare s hsc hmono hS1 p y i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ t, 0 ≤ x' t) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i)
            + ∑ j, volShare s hsc hmono hS1 p y i j * vd p d (y j)) →
          E.U i x' ≤ E.U i (x i)) ∧
      (∀ t, ∑ i, x i t ≤ ∑ i, E.ω i t + ∑ j, y j t) ∧
      (∀ i d, 0 < vd p d (E.ω i) + ∑ j, volShare s hsc hmono hS1 p y i j * vd p d (y j)) ∧
      (∀ j, 0 ≤ val p (y j) ∧ 1 ≤ R j ∧ (R j - 1) * Stot s j (R j) = val p (y j) ∧
        ∀ i, volShare s hsc hmono hS1 p y i j = s j i (R j) / Stot s j (R j) ∧
          volShare s hsc hmono hS1 p y i j * val p (y j) = (R j - 1) * s j i (R j) ∧
          ∀ C, 0 ≤ C → C ≤ Stot s j (R j) → volShare s hsc hmono hS1 p y i j * C ≤ s j i (R j)) := by
  obtain ⟨p, hp, x, y, hy, hx, hf, hsol⟩ :=
    (volEconomy E s hsc hs0 hmono hS1 hfund).share_equilibrium hss
  have hn : ∀ j, 0 ≤ val p (y j) := by
    intro j
    have h := (hy j).2 0 (E.Y_zero j)
    have h0 : val p (0 : D × G → ℝ) = 0 := by simp [val]
    linarith
  refine ⟨p, hp, x, y, fun j => Rj s hsc hmono hS1 j (val p (y j)), hy, hx, hf, hsol,
    fun j => ⟨hn j, Rj_ge_one s hsc hmono hS1 j _, ?_, fun i => ⟨rfl, ?_, ?_⟩⟩⟩
  · have h := Rf_eq (Stot_cont s hsc j) (hmono j) (hS1 j) (le_max_right (val p (y j)) 0)
    rw [max_eq_left (hn j)] at h
    exact h
  · have h := Rf_eq (Stot_cont s hsc j) (hmono j) (hS1 j) (le_max_right (val p (y j)) 0)
    rw [max_eq_left (hn j)] at h
    have hS := (Stot_Rj_pos s hsc hmono hS1 j (val p (y j))).ne'
    unfold volShare
    unfold Rj at hS ⊢
    rw [max_eq_left (hn j)] at hS ⊢
    rw [← h]
    field_simp
  · intro C hC0 hCS
    have hS := Stot_Rj_pos s hsc hmono hS1 j (val p (y j))
    unfold volShare
    rw [div_mul_eq_mul_div, div_le_iff₀ hS]
    exact mul_le_mul_of_nonneg_left hCS (hs0 j i _)

end Voluntary

end EndogenousShares
