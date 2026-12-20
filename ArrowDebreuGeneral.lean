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

/-! ### Small-step lemmas -/

theorem small_step (M : ℝ) (x x' : S → ℝ) (hx : ∀ s, x s + 1 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ s, (1 - t) * x s + t * x' s ≤ M := by
  have hD0 : 0 ≤ ∑ s, |x' s - x s| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hpos : 0 < ∑ s, |x' s - x s| + 2 := by linarith
  refine ⟨1 / (∑ s, |x' s - x s| + 2), div_pos one_pos hpos,
    by rw [div_lt_one hpos]; linarith, fun s => ?_⟩
  have h1 : |x' s - x s| ≤ ∑ s, |x' s - x s| :=
    Finset.single_le_sum (f := fun s => |x' s - x s|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ s)
  have h2 := le_abs_self (x' s - x s)
  have h3 : 1 / (∑ s, |x' s - x s| + 2) * (x' s - x s) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
    linarith
  have h4 := hx s
  have h5 : (1 - 1 / (∑ s, |x' s - x s| + 2)) * x s + 1 / (∑ s, |x' s - x s| + 2) * x' s
      = x s + 1 / (∑ s, |x' s - x s| + 2) * (x' s - x s) := by ring
  linarith

theorem small_scalar (g a : ℝ) (hg : 0 < g) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * a ≤ g := by
  have hA := abs_nonneg a
  have hden : 0 < |a| + g + 1 := by linarith
  refine ⟨g / (|a| + g + 1), div_pos hg hden, by rw [div_lt_one hden]; linarith, ?_⟩
  have h1 : g / (|a| + g + 1) * a ≤ g / (|a| + g + 1) * |a| :=
    mul_le_mul_of_nonneg_left (le_abs_self a) (div_pos hg hden).le
  have h2 : g / (|a| + g + 1) * |a| ≤ g := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_pos hg hg, mul_nonneg hg.le hA]
  linarith

/-- Budget set without an upper bound on consumption. -/
def budgetU (a : S → ℝ) (w : ℝ) : Set (S → ℝ) := {x | (∀ s, 0 ≤ x s) ∧ val a x ≤ w}

/-- A concave utility is semi-strictly quasi-concave. -/
theorem semistrict_of_concave (U : (S → ℝ) → ℝ) (hU : ConcaveOn ℝ Set.univ U)
    (x x' : S → ℝ) (h : U x < U x') (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    U x < U ((1 - t) • x + t • x') := by
  have h1 := hU.2 (Set.mem_univ x) (Set.mem_univ x') (by linarith : (0:ℝ) ≤ 1 - t) ht0.le
    (by ring)
  simp only [smul_eq_mul] at h1
  nlinarith [mul_pos ht0 (sub_pos.2 h)]

/-- With semi-strict quasi-concavity and non-satiation, an optimal bundle exhausts the
budget. -/
theorem budget_binds (U : (S → ℝ) → ℝ)
    (hss : ∀ x x' : S → ℝ, U x < U x' → ∀ t : ℝ, 0 < t → t < 1 →
      U x < U ((1 - t) • x + t • x'))
    (hns : ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ U x < U x')
    (p : S → ℝ) (w : ℝ) (x : S → ℝ) (hx : x ∈ budgetU p w)
    (hopt : ∀ x' ∈ budgetU p w, U x' ≤ U x) : val p x = w := by
  by_contra hne
  have hlt : val p x < w := lt_of_le_of_ne hx.2 hne
  obtain ⟨x', hx'0, hU⟩ := hns x hx.1
  obtain ⟨t, ht0, ht1, ht⟩ := small_scalar (w - val p x) (val p x' - val p x) (by linarith)
  have hz : (1 - t) • x + t • x' ∈ budgetU p w := by
    refine ⟨fun s => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hx.1 s)) (mul_nonneg ht0.le (hx'0 s))
    · rw [val_lin]
      linarith
  exact absurd (hopt _ hz) (not_le.2 (hss x x' hU t ht0 ht1))

/-! ### The economy -/

/-- A private-ownership economy with several firms. -/
structure Economy (I J S : Type*) [Fintype I] [Fintype J] [Fintype S] where
  U : I → (S → ℝ) → ℝ
  U_cont : ∀ i, Continuous (U i)
  U_qc : ∀ i, QuasiconcaveOn ℝ Set.univ (U i)
  ω : I → S → ℝ
  ω_pos : ∀ i s, 0 < ω i s
  θ : I → J → ℝ
  θ_nonneg : ∀ i j, 0 ≤ θ i j
  θ_sum : ∀ j, ∑ i, θ i j = 1
  Y : J → Set (S → ℝ)
  Y_compact : ∀ j, IsCompact (Y j)
  Y_convex : ∀ j, Convex ℝ (Y j)
  Y_zero : ∀ j, (0 : S → ℝ) ∈ Y j
  M : ℝ
  M_nonneg : 0 ≤ M

namespace Economy

variable {J : Type*} [Fintype J] (E : Economy I J S)

def wealth (i : I) (p : S → ℝ) : ℝ :=
  val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p)

theorem wealth_continuous (i : I) : Continuous (E.wealth i) :=
  ((val_continuous (E.ω i)).comp retr_continuous).add
    (continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((profit_continuous (E.Y j) (E.Y_compact j)).comp retr_continuous)))

theorem wealth_pos (i : I) (p : S → ℝ) : 0 < E.wealth i p := by
  have h1 := val_pos (retr p) (retr_mem p) (E.ω i) (E.ω_pos i)
  have h2 : 0 ≤ ∑ j, E.θ i j * profit (E.Y j) (retr p) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (E.θ_nonneg i j)
      (profit_nonneg (E.Y j) (E.Y_compact j) (E.Y_zero j) (retr p)))
  show 0 < val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p)
  linarith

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

def net (pr : (I → S → ℝ) × (J → S → ℝ)) : S → ℝ :=
  ∑ i, pr.1 i - ∑ i, E.ω i - ∑ j, pr.2 j

theorem net_apply (pr : (I → S → ℝ) × (J → S → ℝ)) (s : S) :
    E.net pr s = ∑ i, pr.1 i s - ∑ i, E.ω i s - ∑ j, pr.2 j s := by
  simp [net, Finset.sum_apply]

theorem net_continuous : Continuous E.net := by
  show Continuous (fun pr : (I → S → ℝ) × (J → S → ℝ) =>
    ∑ i, pr.1 i - ∑ i, E.ω i - ∑ j, pr.2 j)
  exact ((continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_fst)).sub
    continuous_const).sub
    (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp continuous_snd))

theorem net_image_convex (A : Set ((I → S → ℝ) × (J → S → ℝ))) (hA : Convex ℝ A) :
    Convex ℝ (E.net '' A) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, hA hu hv ha hb hab, ?_⟩
  funext s
  simp only [E.net_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb' : b = 1 - a := by linarith
  subst hb'
  ring

theorem val_net (p : S → ℝ) (c : (I → S → ℝ) × (J → S → ℝ)) :
    val p (E.net c)
      = ∑ i, val p (c.1 i) - ∑ i, val p (E.ω i) - ∑ j, val p (c.2 j) := by
  have e1 : ∑ s, ∑ i, p s * c.1 i s = ∑ i, ∑ s, p s * c.1 i s := Finset.sum_comm
  have e2 : ∑ s, ∑ i, p s * E.ω i s = ∑ i, ∑ s, p s * E.ω i s := Finset.sum_comm
  have e3 : ∑ s, ∑ j, p s * c.2 j s = ∑ j, ∑ s, p s * c.2 j s := Finset.sum_comm
  unfold val
  simp only [E.net_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e1, e2, e3]

def prof (p : S → ℝ) : Set ((I → S → ℝ) × (J → S → ℝ)) :=
  {x | ∀ i, x i ∈ E.dem i p} ×ˢ {y | ∀ j, y j ∈ supply (E.Y j) (retr p)}

def boxP : Set ((I → S → ℝ) × (J → S → ℝ)) :=
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : S => Set.Icc (0:ℝ) E.M))) ×ˢ
    (Set.pi Set.univ (fun j : J => E.Y j))

def N (p : S → ℝ) : Set (S → ℝ) := E.net '' E.prof p

theorem boxP_compact : IsCompact E.boxP :=
  (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
    (isCompact_univ_pi (fun j => E.Y_compact j))

theorem boxP_convex : Convex ℝ E.boxP :=
  (convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc 0 E.M))).prod
    (convex_pi (fun j _ => E.Y_convex j))

theorem prof_sub (p : S → ℝ) : E.prof p ⊆ E.boxP :=
  fun _ hu => ⟨fun i _ s _ => (hu.1 i).1.1 s, fun j _ => (hu.2 j).1⟩

theorem prof_convex (p : S → ℝ) : Convex ℝ (E.prof p) :=
  Convex.prod (fun _ hx _ hy _ _ ha hb hab i => E.dem_convex i p (hx i) (hy i) ha hb hab)
    (fun _ hx _ hy _ _ ha hb hab j =>
      supply_convex (E.Y j) (E.Y_convex j) (retr p) (hx j) (hy j) ha hb hab)

theorem prof_nonempty (p : S → ℝ) : (E.prof p).Nonempty :=
  Set.Nonempty.prod
    ⟨fun i => (E.dem_nonempty i p).some, fun i => (E.dem_nonempty i p).some_mem⟩
    ⟨fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (retr p)).some,
      fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (retr p)).some_mem⟩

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
  have hs : ∀ j, cb.2 j ∈ supply (E.Y j) (retr l.1) := by
    intro j
    have hc2 : Tendsto (fun n => (c (φ n)).2 j) atTop (𝓝 (cb.2 j)) :=
      (((continuous_apply j).comp continuous_snd).tendsto cb).comp hcb'
    have hr : Tendsto (fun n => retr (u (φ n)).1) atTop (𝓝 (retr l.1)) :=
      (retr_continuous.tendsto l.1).comp h1
    have hmem : (retr l.1, cb.2 j) ∈
        {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ supply (E.Y j) pr.1} :=
      (supply_closedGraph (E.Y j) (E.Y_compact j).isClosed).mem_of_tendsto
        (hr.prodMk_nhds hc2) (Filter.Eventually.of_forall (fun n => (hc (φ n)).2 j))
    exact hmem
  have hn : E.net cb = l.2 := by
    have ha : Tendsto (fun n => E.net (c (φ n))) atTop (𝓝 (E.net cb)) :=
      (E.net_continuous.tendsto cb).comp hcb'
    have hb : (fun n => E.net (c (φ n))) = fun n => (u (φ n)).2 :=
      funext (fun n => hcn (φ n))
    rw [hb] at ha
    exact tendsto_nhds_unique ha h2
  exact ⟨cb, ⟨hd, hs⟩, hn⟩

theorem share_sum (π : J → ℝ) : ∑ i, ∑ j, E.θ i j * π j = ∑ j, π j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, E.θ_sum j, one_mul])

theorem N_walras (p : S → ℝ) (hp : p ∈ priceSimplex S) (n : S → ℝ) (hn : n ∈ E.N p) :
    (∑ s, p s * n s) ≤ 0 := by
  obtain ⟨c, hc, rfl⟩ := hn
  have hr := retr_fix p hp
  show val p (E.net c) ≤ 0
  rw [E.val_net]
  have hy : ∀ j, val p (c.2 j) = profit (E.Y j) p := by
    intro j
    have h := profit_eq (E.Y j) (E.Y_compact j) (retr p) (c.2 j) (hc.2 j)
    rwa [hr] at h
  have hx : ∀ i, val p (c.1 i) ≤ val p (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) p := by
    intro i
    have h : val (retr p) (c.1 i)
        ≤ val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p) := (hc.1 i).1.2
    rwa [hr] at h
  have hsum : ∑ i, val p (c.1 i)
      ≤ ∑ i, (val p (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) p) :=
    Finset.sum_le_sum (fun i _ => hx i)
  rw [Finset.sum_add_distrib, E.share_sum (fun j => profit (E.Y j) p)] at hsum
  rw [Finset.sum_congr rfl (fun j _ => hy j)]
  linarith

/-- Equilibrium with consumption sets `[0, M]^S`. -/
theorem equilibrium_exists :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetW E.M p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetW E.M p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  obtain ⟨p, hp, n, hn, hle⟩ := SetValuedGND.setValued_gnd (E.net '' E.boxP)
    (E.net_image_convex _ E.boxP_convex) (E.boxP_compact.image E.net_continuous)
    (((E.prof_nonempty 0).mono (E.prof_sub 0)).image _)
    E.N (fun p => Set.image_mono (E.prof_sub p))
    (fun p => E.net_image_convex _ (E.prof_convex p))
    (fun p => (E.prof_nonempty p).image _)
    E.N_closed E.N_walras
  obtain ⟨c, hc, rfl⟩ := hn
  have hr := retr_fix p hp
  have hy : ∀ j, val p (c.2 j) = profit (E.Y j) p := by
    intro j
    have h := profit_eq (E.Y j) (E.Y_compact j) (retr p) (c.2 j) (hc.2 j)
    rwa [hr] at h
  refine ⟨p, hp, c.1, c.2, fun j => ⟨(hc.2 j).1, ?_⟩, ?_, ?_⟩
  · intro y' hy'
    have h : val (retr p) y' ≤ val (retr p) (c.2 j) := (hc.2 j).2 y' hy'
    rwa [hr] at h
  · intro i
    have hw : (val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p))
        = val p (E.ω i) + ∑ j, E.θ i j * val p (c.2 j) := by
      rw [hr]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [hy j])
    have h1 : c.1 i ∈ budgetW E.M (retr p)
        (val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p)) := (hc.1 i).1
    have h2 : ∀ x' ∈ budgetW E.M (retr p)
        (val (retr p) (E.ω i) + ∑ j, E.θ i j * profit (E.Y j) (retr p)),
        E.U i x' ≤ E.U i (c.1 i) := (hc.1 i).2
    rw [hw, hr] at h1 h2
    exact ⟨h1, h2⟩
  · intro s
    have h := hle s
    rw [E.net_apply] at h
    linarith

/-- If the consumption bound exceeds everything attainable, it does not bind: the bundles
are optimal in the unbounded budget sets. -/
theorem equilibrium_unbounded
    (hM : ∀ y : J → S → ℝ, (∀ j, y j ∈ E.Y j) →
      ∀ s, ∑ i, E.ω i s + ∑ j, y j s + 1 ≤ E.M)
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s := by
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := E.equilibrium_exists
  refine ⟨p, hp, x, y, hy,
    fun i => ⟨⟨fun s => ((hx i).1.1 s).1, (hx i).1.2⟩, ?_⟩, hf⟩
  intro x' hx'
  by_contra hcon
  have hlt : E.U i (x i) < E.U i x' := lt_of_not_ge hcon
  have hxM : ∀ s, x i s + 1 ≤ E.M := by
    intro s
    have h1 : x i s ≤ ∑ k, x k s :=
      Finset.single_le_sum (f := fun k => x k s) (fun k _ => ((hx k).1.1 s).1)
        (Finset.mem_univ i)
    have h2 := hf s
    have h3 := hM y (fun j => (hy j).1) s
    linarith
  obtain ⟨t, ht0, ht1, htM⟩ := small_step E.M (x i) x' hxM
  have hz : (1 - t) • x i + t • x'
      ∈ budgetW E.M p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) := by
    refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) ((hx i).1.1 s).1)
        (mul_nonneg ht0.le (hx'.1 s))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact htM s
    · rw [val_lin]
      have h1 := mul_le_mul_of_nonneg_left (hx i).1.2 (by linarith : (0:ℝ) ≤ 1 - t)
      have h2 := mul_le_mul_of_nonneg_left hx'.2 ht0.le
      linarith
  exact absurd ((hx i).2 _ hz) (not_le.2 (hss i (x i) x' hlt t ht0 ht1))

/-- A consumption bound larger than everything attainable exists. -/
theorem exists_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : J → S → ℝ, (∀ j, y j ∈ E.Y j) →
    ∀ s, ∑ i, E.ω i s + ∑ j, y j s + 1 ≤ M := by
  have hB : ∀ j, ∃ R : ℝ, ∀ y ∈ E.Y j, ‖y‖ ≤ R :=
    fun j => (E.Y_compact j).isBounded.exists_norm_le
  choose R hR using hB
  have hR0 : ∀ j, 0 ≤ R j := fun j => by
    have h := hR j 0 (E.Y_zero j)
    rwa [norm_zero] at h
  refine ⟨∑ i, ∑ s, E.ω i s + ∑ j, R j + 1, ?_, fun y hy s => ?_⟩
  · have h1 : 0 ≤ ∑ i, ∑ s, E.ω i s :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun s _ => (E.ω_pos i s).le))
    have h2 : 0 ≤ ∑ j, R j := Finset.sum_nonneg (fun j _ => hR0 j)
    linarith
  · have h1 : ∑ i, E.ω i s ≤ ∑ i, ∑ s, E.ω i s :=
      Finset.sum_le_sum (fun i _ =>
        Finset.single_le_sum (f := fun s => E.ω i s) (fun s _ => (E.ω_pos i s).le)
          (Finset.mem_univ s))
    have h2 : ∑ j, y j s ≤ ∑ j, R j :=
      Finset.sum_le_sum (fun j _ => by
        have a := norm_le_pi_norm (y j) s
        have b := hR j (y j) (hy j)
        have c := le_abs_self (y j s)
        rw [Real.norm_eq_abs] at a
        linarith)
    linarith

/-- **Competitive equilibrium of a private-ownership economy.** Unbounded consumption sets,
several firms, and zero price for every good in excess supply. -/
theorem competitive_equilibrium
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x') :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s) ∧
      ∀ s, p s * (∑ i, E.ω i s + ∑ j, y j s - ∑ i, x i s) = 0 := by
  obtain ⟨M', hM'0, hM'⟩ := E.exists_bound
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ :=
    Economy.equilibrium_unbounded { E with M := M', M_nonneg := hM'0 } hM' hss
  refine ⟨p, hp, x, y, hy, hx, hf, ?_⟩
  have hb : ∀ i, val p (x i) = val p (E.ω i) + ∑ j, E.θ i j * val p (y j) :=
    fun i => budget_binds (E.U i) (hss i) (hns i) p _ (x i) (hx i).1 (hx i).2
  have e1 : ∑ s, p s * ∑ i, E.ω i s = ∑ i, val p (E.ω i) := by
    simp only [val, Finset.mul_sum]
    exact Finset.sum_comm
  have e2 : ∑ s, p s * ∑ j, y j s = ∑ j, val p (y j) := by
    simp only [val, Finset.mul_sum]
    exact Finset.sum_comm
  have e3 : ∑ s, p s * ∑ i, x i s = ∑ i, val p (x i) := by
    simp only [val, Finset.mul_sum]
    exact Finset.sum_comm
  have hsum : ∑ i, val p (x i) = ∑ i, val p (E.ω i) + ∑ j, val p (y j) := by
    rw [Finset.sum_congr rfl (fun i _ => hb i), Finset.sum_add_distrib,
      E.share_sum (fun j => val p (y j))]
  have hsplit : ∑ s, p s * (∑ i, E.ω i s + ∑ j, y j s - ∑ i, x i s)
      = ∑ s, p s * ∑ i, E.ω i s + ∑ s, p s * ∑ j, y j s - ∑ s, p s * ∑ i, x i s := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have htot : ∑ s, p s * (∑ i, E.ω i s + ∑ j, y j s - ∑ i, x i s) = 0 := by
    rw [hsplit, e1, e2, e3, hsum]
    ring
  have hnn : ∀ s ∈ Finset.univ, 0 ≤ p s * (∑ i, E.ω i s + ∑ j, y j s - ∑ i, x i s) :=
    fun s _ => mul_nonneg (hp.1 s) (by linarith [hf s])
  intro s
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 htot s (Finset.mem_univ s)

/-- Value of an aggregate equals the sum of values. -/
theorem val_sum {K : Type*} [Fintype K] (p : S → ℝ) (f : K → S → ℝ) :
    ∑ s, p s * ∑ k, f k s = ∑ k, val p (f k) := by
  simp only [val, Finset.mul_sum]
  exact Finset.sum_comm

/-- **First welfare theorem.** At a competitive equilibrium no feasible allocation makes
every household at least as well off and some household strictly better off. -/
theorem first_welfare
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x')
    (p : S → ℝ) (hp : p ∈ priceSimplex S) (x : I → S → ℝ) (y : J → S → ℝ)
    (hy : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j))
    (hx : ∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i))
    (x' : I → S → ℝ) (y' : J → S → ℝ) (hy' : ∀ j, y' j ∈ E.Y j)
    (hx'0 : ∀ i s, 0 ≤ x' i s)
    (hfeas : ∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s)
    (hweak : ∀ i, E.U i (x i) ≤ E.U i (x' i)) :
    ∀ i, ¬ E.U i (x i) < E.U i (x' i) := by
  intro k hk
  have hge : ∀ i, val p (E.ω i) + ∑ j, E.θ i j * val p (y j) ≤ val p (x' i) := by
    intro i
    by_contra h
    have hlt := lt_of_not_ge h
    have hmem : x' i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) :=
      ⟨hx'0 i, hlt.le⟩
    have heq : E.U i (x' i) = E.U i (x i) := le_antisymm ((hx i).2 _ hmem) (hweak i)
    have hb := budget_binds (E.U i) (hss i) (hns i) p _ (x' i) hmem
      (fun z hz => by rw [heq]; exact (hx i).2 z hz)
    linarith
  have hgt : val p (E.ω k) + ∑ j, E.θ k j * val p (y j) < val p (x' k) := by
    by_contra h
    have hmem : x' k ∈ budgetU p (val p (E.ω k) + ∑ j, E.θ k j * val p (y j)) :=
      ⟨hx'0 k, le_of_not_gt h⟩
    exact absurd ((hx k).2 _ hmem) (not_le.2 hk)
  have h1 : ∑ i, (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) < ∑ i, val p (x' i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨k, Finset.mem_univ k, hgt⟩
  rw [Finset.sum_add_distrib, E.share_sum (fun j => val p (y j))] at h1
  have h2 : ∑ j, val p (y' j) ≤ ∑ j, val p (y j) :=
    Finset.sum_le_sum (fun j _ => (hy j).2 _ (hy' j))
  have h3 : ∑ s, p s * ∑ i, x' i s ≤ ∑ s, p s * (∑ i, E.ω i s + ∑ j, y' j s) :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hfeas s) (hp.1 s))
  have hs : ∑ s, p s * (∑ i, E.ω i s + ∑ j, y' j s)
      = ∑ s, p s * ∑ i, E.ω i s + ∑ s, p s * ∑ j, y' j s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hs, val_sum, val_sum, val_sum] at h3
  linarith

/-- **Existence of a Pareto-efficient competitive equilibrium.** -/
theorem efficient_equilibrium
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x') :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s) ∧
      ∀ (x' : I → S → ℝ) (y' : J → S → ℝ), (∀ j, y' j ∈ E.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s) →
        (∀ i, E.U i (x i) ≤ E.U i (x' i)) → ∀ i, ¬ E.U i (x i) < E.U i (x' i) := by
  obtain ⟨p, hp, x, y, hy, hx, hf, _⟩ := E.competitive_equilibrium hss hns
  exact ⟨p, hp, x, y, hy, hx, hf, fun x' y' hy' hx'0 hfeas hweak =>
    E.first_welfare hss hns p hp x y hy hx x' y' hy' hx'0 hfeas hweak⟩

/-- Dividends exhaust profit: all firm income is paid to owners, none to fixed claims. -/
theorem dividends_exhaust_profit (p : S → ℝ) (y : J → S → ℝ) :
    ∑ i, ∑ j, E.θ i j * val p (y j) = ∑ j, val p (y j) :=
  E.share_sum (fun j => val p (y j))

/-- At profit-maximising plans no owner receives a negative dividend from any firm. -/
theorem dividend_nonneg (p : S → ℝ) (y : J → S → ℝ)
    (hy : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) (i : I) (j : J) :
    0 ≤ E.θ i j * val p (y j) := by
  have h := (hy j).2 0 (E.Y_zero j)
  have h0 : val p (0 : S → ℝ) = 0 := by simp [val]
  rw [h0] at h
  exact mul_nonneg (E.θ_nonneg i j) h

/-- The concrete two-household, two-firm, two-good economy used in the
witness: distinct linear tastes `U i x = x 0 + (i + 1) * x 1`,
endowments `ω i s = i + s + 1`, every household owns half of each firm,
each firm has production set the convex hull of inaction and `![1, -1]`,
box bound `M = 4`. -/
noncomputable def witnessEconomy : Economy (Fin 2) (Fin 2) (Fin 2) where
  U := fun i x => x 0 + ((i.val : ℝ) + 1) * x 1
  U_cont := by intro i; continuity
  U_qc := by
    intro i c x hx y hy a b ha hb hab
    have hlin : (a • x + b • y) 0 + ((i.val : ℝ) + 1) * (a • x + b • y) 1
        = a * (x 0 + ((i.val : ℝ) + 1) * x 1)
          + b * (y 0 + ((i.val : ℝ) + 1) * y 1) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨trivial, ?_⟩
    show c ≤ (a • x + b • y) 0 + ((i.val : ℝ) + 1) * (a • x + b • y) 1
    rw [hlin]
    have hx2 : c ≤ x 0 + ((i.val : ℝ) + 1) * x 1 := hx.2
    have hy2 : c ≤ y 0 + ((i.val : ℝ) + 1) * y 1 := hy.2
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  ω := fun i s => (i.val : ℝ) + (s.val : ℝ) + 1
  ω_pos := by
    intro i s
    fin_cases i <;> fin_cases s <;> norm_num
  θ := fun _ _ => 1 / 2
  θ_nonneg := by intro i j; norm_num
  θ_sum := by intro j; norm_num [Fin.sum_univ_two]
  Y := fun _ => convexHull ℝ ({0, ![1, -1]} : Set (Fin 2 → ℝ))
  Y_compact := fun _ => (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  Y_convex := fun _ => convex_convexHull ℝ _
  Y_zero := fun _ => subset_convexHull ℝ _ (by simp)
  M := 4
  M_nonneg := by norm_num

/-- Non-vacuity witness for `competitive_equilibrium`: the concrete
economy `witnessEconomy` satisfies every structure field, the two extra
hypotheses `hss` (semi-strict quasi-concavity) and `hns`
(non-satiation) hold for its linear tastes, and the headline is applied. -/
theorem witness_competitive_equilibrium :
    witnessEconomy.U 0 ![0, 1] = 1 ∧ witnessEconomy.U 1 ![0, 1] = 2 ∧
    witnessEconomy.ω 0 0 = 1 ∧ witnessEconomy.ω 1 1 = 3 ∧
    (![1, -1] : Fin 2 → ℝ) ∈ witnessEconomy.Y 0 ∧
    (∀ (i : Fin 2) (x x' : Fin 2 → ℝ),
      witnessEconomy.U i x < witnessEconomy.U i x' →
      ∀ t : ℝ, 0 < t → t < 1 →
        witnessEconomy.U i x
          < witnessEconomy.U i ((1 - t) • x + t • x')) ∧
    (∀ (i : Fin 2) (x : Fin 2 → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : Fin 2 → ℝ, (∀ s, 0 ≤ x' s) ∧
        witnessEconomy.U i x < witnessEconomy.U i x') ∧
    ∃ p ∈ priceSimplex (Fin 2), ∃ x : Fin 2 → Fin 2 → ℝ,
      ∃ y : Fin 2 → Fin 2 → ℝ,
        (∀ j, y j ∈ witnessEconomy.Y j ∧
          ∀ y' ∈ witnessEconomy.Y j, val p y' ≤ val p (y j)) ∧
        (∀ i, x i ∈ budgetU p
            (val p (witnessEconomy.ω i)
              + ∑ j, witnessEconomy.θ i j * val p (y j)) ∧
          ∀ x' ∈ budgetU p
              (val p (witnessEconomy.ω i)
                + ∑ j, witnessEconomy.θ i j * val p (y j)),
            witnessEconomy.U i x' ≤ witnessEconomy.U i (x i)) ∧
        (∀ s, ∑ i, x i s ≤ ∑ i, witnessEconomy.ω i s + ∑ j, y j s) ∧
        ∀ s, p s * (∑ i, witnessEconomy.ω i s + ∑ j, y j s
          - ∑ i, x i s) = 0 := by
  have hss : ∀ (i : Fin 2) (x x' : Fin 2 → ℝ),
      witnessEconomy.U i x < witnessEconomy.U i x' →
      ∀ t : ℝ, 0 < t → t < 1 →
        witnessEconomy.U i x
          < witnessEconomy.U i ((1 - t) • x + t • x') := by
    intro i x x' h t ht0 _
    have hlin : witnessEconomy.U i ((1 - t) • x + t • x')
        = (1 - t) * witnessEconomy.U i x + t * witnessEconomy.U i x' := by
      show ((1 - t) • x + t • x') 0
          + ((i.val : ℝ) + 1) * ((1 - t) • x + t • x') 1
        = (1 - t) * (x 0 + ((i.val : ℝ) + 1) * x 1)
          + t * (x' 0 + ((i.val : ℝ) + 1) * x' 1)
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    nlinarith [mul_pos ht0 (sub_pos.2 h)]
  have hns : ∀ (i : Fin 2) (x : Fin 2 → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : Fin 2 → ℝ, (∀ s, 0 ≤ x' s) ∧
        witnessEconomy.U i x < witnessEconomy.U i x' := by
    intro i x hx
    refine ⟨fun s => x s + 1, fun s => by linarith [hx s], ?_⟩
    show x 0 + ((i.val : ℝ) + 1) * x 1
      < (x 0 + 1) + ((i.val : ℝ) + 1) * (x 1 + 1)
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    subset_convexHull ℝ _ (by simp), hss, hns,
    witnessEconomy.competitive_equilibrium hss hns⟩

/-- NEGATIVE for `competitive_equilibrium`, dropping the named field
`Y_compact`. The same tastes, endowments and shares, but with every
firm's production set `Set.univ` (still convex, still containing
inaction): at any simplex price some good has positive price, firm
profit is unbounded above, and no plan maximises it, so the headline
conclusion is false. -/
theorem competitive_equilibrium_NEGATIVE :
    (∀ _j : Fin 2, Convex ℝ (Set.univ : Set (Fin 2 → ℝ))) ∧
    (∀ _j : Fin 2, (0 : Fin 2 → ℝ) ∈ (Set.univ : Set (Fin 2 → ℝ))) ∧
    ¬ ∃ p ∈ priceSimplex (Fin 2), ∃ x : Fin 2 → Fin 2 → ℝ,
        ∃ y : Fin 2 → Fin 2 → ℝ,
          (∀ j, y j ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧
            ∀ y' ∈ (Set.univ : Set (Fin 2 → ℝ)), val p y' ≤ val p (y j)) ∧
          (∀ i, x i ∈ budgetU p
              (val p (witnessEconomy.ω i)
                + ∑ j, witnessEconomy.θ i j * val p (y j)) ∧
            ∀ x' ∈ budgetU p
                (val p (witnessEconomy.ω i)
                  + ∑ j, witnessEconomy.θ i j * val p (y j)),
              witnessEconomy.U i x' ≤ witnessEconomy.U i (x i)) ∧
          (∀ s, ∑ i, x i s ≤ ∑ i, witnessEconomy.ω i s + ∑ j, y j s) ∧
          ∀ s, p s * (∑ i, witnessEconomy.ω i s + ∑ j, y j s
            - ∑ i, x i s) = 0 := by
  refine ⟨fun _ => convex_univ, fun _ => trivial, ?_⟩
  rintro ⟨p, hp, _x, y, hy, _hdem, _hclear, _hzero⟩
  obtain ⟨hpnn, hpsum⟩ := hp
  have hex : ∃ s, 0 < p s := by
    by_contra h
    push Not at h
    have h0 : ∑ s, p s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
    rw [hpsum] at h0
    norm_num at h0
  obtain ⟨s, hs⟩ := hex
  set y' : Fin 2 → ℝ := fun t => y 0 t + if t = s then 1 else 0 with hy'
  have hval : val p y' = val p (y 0) + p s := by
    simp [val, hy', mul_add, Finset.sum_add_distrib]
  have hle := (hy 0).2 y' trivial
  rw [hval] at hle
  linarith

end Economy

end ArrowDebreu

end

#print axioms ArrowDebreu.semistrict_of_concave
#print axioms ArrowDebreu.budget_binds
#print axioms ArrowDebreu.Economy.N_closed
#print axioms ArrowDebreu.Economy.N_walras
#print axioms ArrowDebreu.Economy.equilibrium_exists
#print axioms ArrowDebreu.Economy.equilibrium_unbounded
#print axioms ArrowDebreu.Economy.exists_bound
#print axioms ArrowDebreu.Economy.competitive_equilibrium
#print axioms ArrowDebreu.Economy.first_welfare
#print axioms ArrowDebreu.Economy.efficient_equilibrium
#print axioms ArrowDebreu.Economy.dividends_exhaust_profit
#print axioms ArrowDebreu.Economy.dividend_nonneg
#print axioms ArrowDebreu.Economy.witness_competitive_equilibrium
#print axioms ArrowDebreu.Economy.competitive_equilibrium_NEGATIVE
