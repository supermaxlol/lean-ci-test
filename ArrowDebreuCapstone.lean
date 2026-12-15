import GEOverlap
import MaximumTheorem
import SetValuedGND

set_option linter.unusedSectionVars false

open GEOverlap

/-!
Stage 260: Arrow–Debreu existence with production, from primitives.

Primitives: finitely many households with continuous quasi-concave utility, strictly
positive endowments and non-negative profit shares summing to one; one compact convex
production set containing inaction; consumption sets `[0, M]^S`.

`Economy.equilibrium_exists` — there are a simplex price `p`, a production plan `y` that
maximises profit over the production set, and consumption bundles `x i` that maximise
utility over each household's budget set (endowment value plus profit share), with total
consumption no larger than total endowment plus net output in every good.

No strict concavity or strict convexity is assumed: demand and supply are correspondences,
built with the maximum theorem (`MaximumTheorem`) and cleared with the set-valued
Gale–Nikaido–Debreu theorem (`SetValuedGND`).
-/

noncomputable section

open BigOperators Filter Topology MaximumTheorem

namespace ArrowDebreu

variable {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]

/-! ### A continuous retraction of price space onto the simplex -/

def posSum (p : S → ℝ) : ℝ := ∑ s, max (p s) 0

def gap (p : S → ℝ) : ℝ := |1 - posSum p|

def retr (p : S → ℝ) : S → ℝ :=
  fun s => (max (p s) 0 + gap p / (Fintype.card S : ℝ)) / (posSum p + gap p)

theorem den_pos (p : S → ℝ) : 0 < posSum p + gap p := by
  have h := le_abs_self (1 - posSum p)
  unfold gap
  linarith

theorem retr_mem (p : S → ℝ) : retr p ∈ priceSimplex S := by
  have hd := den_pos p
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hg : 0 ≤ gap p := abs_nonneg _
  refine ⟨fun s => ?_, ?_⟩
  · show 0 ≤ (max (p s) 0 + gap p / (Fintype.card S : ℝ)) / (posSum p + gap p)
    exact div_nonneg (add_nonneg (le_max_right _ _) (div_nonneg hg hn.le)) hd.le
  · show ∑ s, (max (p s) 0 + gap p / (Fintype.card S : ℝ)) / (posSum p + gap p) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have h : (Fintype.card S : ℝ) * (gap p / (Fintype.card S : ℝ)) = gap p := by
      have := hn.ne'
      field_simp
    rw [h]
    exact div_self hd.ne'

theorem retr_fix (p : S → ℝ) (hp : p ∈ priceSimplex S) : retr p = p := by
  have hT : posSum p = 1 := by
    have h : posSum p = ∑ s, p s := Finset.sum_congr rfl (fun s _ => max_eq_left (hp.1 s))
    rw [h, hp.2]
  have hg : gap p = 0 := by
    unfold gap
    rw [hT]
    simp
  funext s
  show (max (p s) 0 + gap p / (Fintype.card S : ℝ)) / (posSum p + gap p) = p s
  rw [hT, hg, max_eq_left (hp.1 s)]
  simp

theorem retr_continuous : Continuous (retr : (S → ℝ) → S → ℝ) := by
  have hT : Continuous (posSum : (S → ℝ) → ℝ) :=
    continuous_finsetSum _ (fun s _ => (continuous_apply s).max continuous_const)
  have hg : Continuous (gap : (S → ℝ) → ℝ) :=
    continuous_abs.comp (continuous_const.sub hT)
  apply continuous_pi
  intro s
  exact (((continuous_apply s).max continuous_const).add (hg.div_const _)).div
    (hT.add hg) (fun p => (den_pos p).ne')

/-! ### Profit -/

/-- Maximal profit over the production set at prices `a`. -/
def profit (Y : Set (S → ℝ)) (a : S → ℝ) : ℝ := sSup ((fun y => val a y) '' Y)

theorem profit_continuous (Y : Set (S → ℝ)) (hY : IsCompact Y) : Continuous (profit Y) :=
  hY.continuous_sSup (f := fun (a : S → ℝ) (y : S → ℝ) => val a y) val_continuous_pair

theorem le_profit (Y : Set (S → ℝ)) (hY : IsCompact Y) (a y : S → ℝ) (hy : y ∈ Y) :
    val a y ≤ profit Y a :=
  le_csSup (hY.image (val_continuous_right a)).bddAbove (Set.mem_image_of_mem _ hy)

theorem profit_eq (Y : Set (S → ℝ)) (hY : IsCompact Y) (a y : S → ℝ) (hy : y ∈ supply Y a) :
    val a y = profit Y a :=
  le_antisymm (le_profit Y hY a y hy.1)
    (csSup_le ⟨_, Set.mem_image_of_mem _ hy.1⟩
      (by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'))

theorem profit_nonneg (Y : Set (S → ℝ)) (hY : IsCompact Y) (h0 : (0 : S → ℝ) ∈ Y)
    (a : S → ℝ) : 0 ≤ profit Y a := by
  have h := le_profit Y hY a 0 h0
  have h' : val a (0 : S → ℝ) = 0 := by simp [val]
  linarith

/-! ### Budget sets with a wealth level -/

def budgetW (M : ℝ) (a : S → ℝ) (w : ℝ) : Set (S → ℝ) :=
  {x | (∀ s, 0 ≤ x s ∧ x s ≤ M) ∧ val a x ≤ w}

theorem box_closed {T : Type*} [TopologicalSpace T] (M : ℝ) (g : T → S → ℝ)
    (hg : Continuous g) : IsClosed {t : T | ∀ s, 0 ≤ g t s ∧ g t s ≤ M} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter (fun s =>
    (isClosed_le continuous_const ((continuous_apply s).comp hg)).inter
      (isClosed_le ((continuous_apply s).comp hg) continuous_const))

theorem budgetW_convex (M : ℝ) (a : S → ℝ) (w : ℝ) : Convex ℝ (budgetW M a w) := by
  intro x hx y hy α β hα hβ hαβ
  have h3 : α * M + β * M = M := by rw [← add_mul, hαβ, one_mul]
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hx.1 s).1) (mul_nonneg hβ (hy.1 s).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 s).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hy.1 s).2 hβ
    linarith
  · rw [val_lin]
    have h1 := mul_le_mul_of_nonneg_left hx.2 hα
    have h2 := mul_le_mul_of_nonneg_left hy.2 hβ
    have h4 : α * w + β * w = w := by rw [← add_mul, hαβ, one_mul]
    linarith

theorem budgetW_compact (M : ℝ) (a : S → ℝ) (w : ℝ) : IsCompact (budgetW M a w) := by
  have hcl : IsClosed (budgetW M a w) :=
    (box_closed M (fun x : S → ℝ => x) continuous_id).inter
      (isClosed_le (val_continuous_right a) continuous_const)
  have hsub : budgetW M a w ⊆ Set.pi Set.univ (fun _ : S => Set.Icc (0:ℝ) M) :=
    fun x hx s _ => hx.1 s
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hcl hsub

theorem budgetW_closedGraph (M : ℝ) (a : (S → ℝ) → (S → ℝ)) (ha : Continuous a)
    (W : (S → ℝ) → ℝ) (hW : Continuous W) :
    IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ budgetW M (a pr.1) (W pr.1)} := by
  have hv : Continuous (fun pr : (S → ℝ) × (S → ℝ) => val (a pr.1) pr.2) :=
    val_continuous_pair.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  exact (box_closed M (fun pr : (S → ℝ) × (S → ℝ) => pr.2) continuous_snd).inter
    (isClosed_le hv (hW.comp continuous_fst))

/-- Scaling factor that brings a bundle of value `v` inside wealth `w`. -/
def scale (w v : ℝ) : ℝ := w / max v w

theorem scale_nonneg (w v : ℝ) (hw : 0 < w) : 0 ≤ scale w v :=
  div_nonneg hw.le (lt_max_of_lt_right hw).le

theorem scale_le_one (w v : ℝ) (hw : 0 < w) : scale w v ≤ 1 :=
  (div_le_one (lt_max_of_lt_right hw)).2 (le_max_right _ _)

theorem scale_mul_le (w v : ℝ) (hw : 0 < w) : scale w v * v ≤ w := by
  have h1 : scale w v * v ≤ scale w v * max v w :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (scale_nonneg w v hw)
  have h2 : scale w v * max v w = w := div_mul_cancel₀ _ (lt_max_of_lt_right hw).ne'
  linarith

/-- The budget correspondence is lower hemicontinuous when wealth is continuous and
strictly positive. -/
theorem budgetW_lhc (M : ℝ) (a : (S → ℝ) → (S → ℝ)) (ha : Continuous a)
    (W : (S → ℝ) → ℝ) (hW : Continuous W) (hWpos : ∀ p, 0 < W p)
    (p y : S → ℝ) (hy : y ∈ budgetW M (a p) (W p)) (q : ℕ → S → ℝ)
    (hq : Tendsto q atTop (𝓝 p)) :
    ∃ w : ℕ → (S → ℝ), (∀ n, w n ∈ budgetW M (a (q n)) (W (q n))) ∧
      Tendsto w atTop (𝓝 y) := by
  refine ⟨fun n s => scale (W (q n)) (val (a (q n)) y) * y s,
    fun n => ⟨fun s => ⟨mul_nonneg (scale_nonneg _ _ (hWpos _)) (hy.1 s).1, ?_⟩, ?_⟩, ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (scale_le_one (W (q n)) (val (a (q n)) y) (hWpos _)) (hy.1 s).1
    have h' := (hy.1 s).2
    linarith
  · have hv : val (a (q n)) (fun s => scale (W (q n)) (val (a (q n)) y) * y s)
        = scale (W (q n)) (val (a (q n)) y) * val (a (q n)) y := by
      simp only [val, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    show val (a (q n)) (fun s => scale (W (q n)) (val (a (q n)) y) * y s) ≤ W (q n)
    rw [hv]
    exact scale_mul_le _ _ (hWpos _)
  · have hW' : Tendsto (fun n => W (q n)) atTop (𝓝 (W p)) := (hW.tendsto p).comp hq
    have hv' : Tendsto (fun n => val (a (q n)) y) atTop (𝓝 (val (a p) y)) :=
      ((val_continuous y).tendsto (a p)).comp ((ha.tendsto p).comp hq)
    have hmax : max (val (a p) y) (W p) = W p := max_eq_right hy.2
    have htt : Tendsto (fun n => scale (W (q n)) (val (a (q n)) y)) atTop (𝓝 1) := by
      have h := hW'.div (hv'.max hW') (by rw [hmax]; exact (hWpos p).ne')
      rw [hmax, div_self (hWpos p).ne'] at h
      exact h
    rw [tendsto_pi_nhds]
    intro s
    have h := htt.mul_const (y s)
    rw [one_mul] at h
    exact h

/-! ### The economy -/

/-- A private-ownership production economy. -/
structure Economy (I S : Type*) [Fintype I] [Fintype S] where
  U : I → (S → ℝ) → ℝ
  U_cont : ∀ i, Continuous (U i)
  U_qc : ∀ i, QuasiconcaveOn ℝ Set.univ (U i)
  ω : I → S → ℝ
  ω_pos : ∀ i s, 0 < ω i s
  θ : I → ℝ
  θ_nonneg : ∀ i, 0 ≤ θ i
  θ_sum : ∑ i, θ i = 1
  Y : Set (S → ℝ)
  Y_compact : IsCompact Y
  Y_convex : Convex ℝ Y
  Y_zero : (0 : S → ℝ) ∈ Y
  M : ℝ
  M_nonneg : 0 ≤ M

namespace Economy

variable (E : Economy I S)

/-- Household wealth: endowment value plus profit share, at the retracted price. -/
def wealth (i : I) (p : S → ℝ) : ℝ :=
  val (retr p) (E.ω i) + E.θ i * profit E.Y (retr p)

theorem wealth_continuous (i : I) : Continuous (E.wealth i) :=
  ((val_continuous (E.ω i)).comp retr_continuous).add
    (continuous_const.mul ((profit_continuous E.Y E.Y_compact).comp retr_continuous))

theorem wealth_pos (i : I) (p : S → ℝ) : 0 < E.wealth i p := by
  have h1 := val_pos (retr p) (retr_mem p) (E.ω i) (E.ω_pos i)
  have h2 := mul_nonneg (E.θ_nonneg i) (profit_nonneg E.Y E.Y_compact E.Y_zero (retr p))
  show 0 < val (retr p) (E.ω i) + E.θ i * profit E.Y (retr p)
  linarith

/-- Household demand correspondence. -/
def dem (i : I) (p : S → ℝ) : Set (S → ℝ) :=
  argmax (fun pr : (S → ℝ) × (S → ℝ) => E.U i pr.2)
    (fun q => budgetW E.M (retr q) (E.wealth i q)) p

theorem dem_closed (i : I) :
    IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.dem i pr.1} :=
  argmax_closedGraph _ ((E.U_cont i).comp continuous_snd) _
    (budgetW_closedGraph E.M retr retr_continuous _ (E.wealth_continuous i))
    (budgetW_lhc E.M retr retr_continuous _ (E.wealth_continuous i) (E.wealth_pos i))

theorem dem_nonempty (i : I) (p : S → ℝ) : (E.dem i p).Nonempty := by
  have hne : (budgetW E.M (retr p) (E.wealth i p)).Nonempty := by
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, E.M_nonneg⟩, ?_⟩
    have h0 : val (retr p) (fun _ => (0:ℝ)) = 0 := by simp [val]
    rw [h0]
    exact (E.wealth_pos i p).le
  exact argmax_nonempty _ _ p (budgetW_compact _ _ _) hne (E.U_cont i)

theorem dem_convex (i : I) (p : S → ℝ) : Convex ℝ (E.dem i p) := by
  apply argmax_convex
  intro r a ha b hb α β hα hβ hαβ
  have ha2 : r ≤ E.U i a := ha.2
  have hb2 : r ≤ E.U i b := hb.2
  refine ⟨budgetW_convex _ _ _ ha.1 hb.1 hα hβ hαβ, ?_⟩
  exact (E.U_qc i r ⟨Set.mem_univ a, ha2⟩ ⟨Set.mem_univ b, hb2⟩ hα hβ hαβ).2

/-- Net excess demand of a consumption profile and a production plan. -/
def net (pr : (I → S → ℝ) × (S → ℝ)) : S → ℝ := ∑ i, pr.1 i - ∑ i, E.ω i - pr.2

theorem net_apply (pr : (I → S → ℝ) × (S → ℝ)) (s : S) :
    E.net pr s = ∑ i, pr.1 i s - ∑ i, E.ω i s - pr.2 s := by
  simp [net, Finset.sum_apply]

theorem net_continuous : Continuous E.net := by
  show Continuous (fun pr : (I → S → ℝ) × (S → ℝ) => ∑ i, pr.1 i - ∑ i, E.ω i - pr.2)
  exact ((continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_fst)).sub
    continuous_const).sub continuous_snd

theorem net_image_convex (A : Set ((I → S → ℝ) × (S → ℝ))) (hA : Convex ℝ A) :
    Convex ℝ (E.net '' A) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, hA hu hv ha hb hab, ?_⟩
  funext s
  simp only [E.net_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hb' : b = 1 - a := by linarith
  subst hb'
  ring

theorem val_net (p : S → ℝ) (c : (I → S → ℝ) × (S → ℝ)) :
    val p (E.net c) = ∑ i, val p (c.1 i) - ∑ i, val p (E.ω i) - val p c.2 := by
  have e1 : ∑ s, ∑ i, p s * c.1 i s = ∑ i, ∑ s, p s * c.1 i s := Finset.sum_comm
  have e2 : ∑ s, ∑ i, p s * E.ω i s = ∑ i, ∑ s, p s * E.ω i s := Finset.sum_comm
  unfold val
  simp only [E.net_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e1, e2]

/-- Optimal consumption profiles paired with optimal production plans. -/
def prof (p : S → ℝ) : Set ((I → S → ℝ) × (S → ℝ)) :=
  {x | ∀ i, x i ∈ E.dem i p} ×ˢ supply E.Y (retr p)

/-- All feasible-in-the-box profiles paired with production plans. -/
def boxP : Set ((I → S → ℝ) × (S → ℝ)) :=
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : S => Set.Icc (0:ℝ) E.M))) ×ˢ E.Y

/-- Net excess-demand correspondence. -/
def N (p : S → ℝ) : Set (S → ℝ) := E.net '' E.prof p

theorem boxP_compact : IsCompact E.boxP :=
  (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod E.Y_compact

theorem boxP_convex : Convex ℝ E.boxP :=
  (convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc 0 E.M))).prod E.Y_convex

theorem prof_sub (p : S → ℝ) : E.prof p ⊆ E.boxP :=
  fun _ hu => ⟨fun i _ s _ => (hu.1 i).1.1 s, hu.2.1⟩

theorem prof_convex (p : S → ℝ) : Convex ℝ (E.prof p) :=
  Convex.prod (fun _ hx _ hy _ _ ha hb hab i => E.dem_convex i p (hx i) (hy i) ha hb hab)
    (supply_convex E.Y E.Y_convex (retr p))

theorem prof_nonempty (p : S → ℝ) : (E.prof p).Nonempty :=
  Set.Nonempty.prod
    ⟨fun i => (E.dem_nonempty i p).some, fun i => (E.dem_nonempty i p).some_mem⟩
    (supply_nonempty E.Y E.Y_compact ⟨0, E.Y_zero⟩ (retr p))

theorem N_closed : IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.N pr.1} := by
  apply IsSeqClosed.isClosed
  intro u l hu hl
  have hu' : ∀ n, ∃ c, c ∈ E.prof (u n).1 ∧ E.net c = (u n).2 := fun n => hu n
  choose c hc hcn using hu'
  obtain ⟨cb, _, φ, hφ, hcb⟩ := E.boxP_compact.tendsto_subseq (fun n => E.prof_sub _ (hc n))
  have hcb' : Tendsto (fun n => c (φ n)) atTop (𝓝 cb) := hcb
  have hlφ : Tendsto (fun n => u (φ n)) atTop (𝓝 l) := hl.comp hφ.tendsto_atTop
  have h1 : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 l.1) :=
    (continuous_fst.tendsto l).comp hlφ
  have h2 : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 l.2) :=
    (continuous_snd.tendsto l).comp hlφ
  have hd : ∀ i, cb.1 i ∈ E.dem i l.1 := by
    intro i
    have hci : Tendsto (fun n => (c (φ n)).1 i) atTop (𝓝 (cb.1 i)) :=
      (((continuous_apply i).comp continuous_fst).tendsto cb).comp hcb'
    have hmem : (l.1, cb.1 i) ∈ {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.dem i pr.1} :=
      (E.dem_closed i).mem_of_tendsto (h1.prodMk_nhds hci)
        (Filter.Eventually.of_forall (fun n => (hc (φ n)).1 i))
    exact hmem
  have hs : cb.2 ∈ supply E.Y (retr l.1) := by
    have hc2 : Tendsto (fun n => (c (φ n)).2) atTop (𝓝 cb.2) :=
      (continuous_snd.tendsto cb).comp hcb'
    have hr : Tendsto (fun n => retr (u (φ n)).1) atTop (𝓝 (retr l.1)) :=
      (retr_continuous.tendsto l.1).comp h1
    have hmem : (retr l.1, cb.2) ∈ {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ supply E.Y pr.1} :=
      (supply_closedGraph E.Y E.Y_compact.isClosed).mem_of_tendsto (hr.prodMk_nhds hc2)
        (Filter.Eventually.of_forall (fun n => (hc (φ n)).2))
    exact hmem
  have hn : E.net cb = l.2 := by
    have ha : Tendsto (fun n => E.net (c (φ n))) atTop (𝓝 (E.net cb)) :=
      (E.net_continuous.tendsto cb).comp hcb'
    have hb : (fun n => E.net (c (φ n))) = fun n => (u (φ n)).2 :=
      funext (fun n => hcn (φ n))
    rw [hb] at ha
    exact tendsto_nhds_unique ha h2
  exact ⟨cb, ⟨hd, hs⟩, hn⟩

/-- Walras' law for the net correspondence. -/
theorem N_walras (p : S → ℝ) (hp : p ∈ priceSimplex S) (n : S → ℝ) (hn : n ∈ E.N p) :
    (∑ s, p s * n s) ≤ 0 := by
  obtain ⟨c, hc, rfl⟩ := hn
  have hr := retr_fix p hp
  show val p (E.net c) ≤ 0
  rw [E.val_net]
  have hy : val p c.2 = profit E.Y p := by
    have h := profit_eq E.Y E.Y_compact (retr p) c.2 hc.2
    rwa [hr] at h
  have hx : ∀ i, val p (c.1 i) ≤ val p (E.ω i) + E.θ i * profit E.Y p := by
    intro i
    have h : val (retr p) (c.1 i) ≤ val (retr p) (E.ω i) + E.θ i * profit E.Y (retr p) :=
      (hc.1 i).1.2
    rwa [hr] at h
  have hsum : ∑ i, val p (c.1 i) ≤ ∑ i, (val p (E.ω i) + E.θ i * profit E.Y p) :=
    Finset.sum_le_sum (fun i _ => hx i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.θ_sum, one_mul] at hsum
  linarith

/-- **Arrow–Debreu existence with production.** -/
theorem equilibrium_exists :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y ∈ E.Y,
      (∀ y' ∈ E.Y, val p y' ≤ val p y) ∧
      (∀ i, x i ∈ budgetW E.M p (val p (E.ω i) + E.θ i * val p y) ∧
        ∀ x' ∈ budgetW E.M p (val p (E.ω i) + E.θ i * val p y), E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + y s := by
  obtain ⟨p, hp, n, hn, hle⟩ := SetValuedGND.setValued_gnd (E.net '' E.boxP)
    (E.net_image_convex _ E.boxP_convex) (E.boxP_compact.image E.net_continuous)
    (((E.prof_nonempty 0).mono (E.prof_sub 0)).image _)
    E.N (fun p => Set.image_mono (E.prof_sub p))
    (fun p => E.net_image_convex _ (E.prof_convex p))
    (fun p => (E.prof_nonempty p).image _)
    E.N_closed E.N_walras
  obtain ⟨c, hc, rfl⟩ := hn
  have hr := retr_fix p hp
  have hy : val p c.2 = profit E.Y p := by
    have h := profit_eq E.Y E.Y_compact (retr p) c.2 hc.2
    rwa [hr] at h
  refine ⟨p, hp, c.1, c.2, hc.2.1, ?_, ?_, ?_⟩
  · intro y' hy'
    have h : val (retr p) y' ≤ val (retr p) c.2 := hc.2.2 y' hy'
    rwa [hr] at h
  · intro i
    have h1 : c.1 i ∈ budgetW E.M (retr p)
        (val (retr p) (E.ω i) + E.θ i * profit E.Y (retr p)) := (hc.1 i).1
    have h2 : ∀ x' ∈ budgetW E.M (retr p)
        (val (retr p) (E.ω i) + E.θ i * profit E.Y (retr p)), E.U i x' ≤ E.U i (c.1 i) :=
      (hc.1 i).2
    rw [hr, ← hy] at h1 h2
    exact ⟨h1, h2⟩
  · intro s
    have h := hle s
    rw [E.net_apply] at h
    linarith

end Economy

end ArrowDebreu

end

#print axioms ArrowDebreu.retr_continuous
#print axioms ArrowDebreu.profit_continuous
#print axioms ArrowDebreu.budgetW_lhc
#print axioms ArrowDebreu.Economy.dem_closed
#print axioms ArrowDebreu.Economy.N_closed
#print axioms ArrowDebreu.Economy.N_walras
#print axioms ArrowDebreu.Economy.equilibrium_exists
