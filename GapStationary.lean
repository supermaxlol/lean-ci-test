import LetacAe
import WindowStationary
import Mathlib.Probability.BorelCantelli

/-! Stage 621 (draft): a unique stationary share law, and convergence in law to it, when contribution gaps are
unbounded.

Windows `b ∈ B` of `2L` periods are i.i.d. with law `ν`. Returns satisfy `gmin ≤ g ≤ G` (`gmin > 0`), contributions
`e ≥ 0`, and `∑ g + ∑ e ≤ Dt` in every period (`GBounds`). Nothing is required of a typical window: any household
may contribute nothing in it. A window is *good* (`b ∈ Gd`) when every household contributes at least `ε` in its
first half and again in its second half. The only requirement is `ν(Gd) > 0`. Gaps between contributions are then
unbounded (they are geometric when good windows are the only ones with contributions).

(i)   `step_weak`, `window_weak`: one share step, and so one window of any kind, never increases the ratio bound:
      `Rb x z R ⇒ Rb (next x) (next z) R` for every `e ≥ 0`. (Each ratio `(x g + e)/(z g + e)` lies between
      `x/z` and `1`, and some ratio is `≥ 1`, some `≤ 1`, because both vectors sum to `1`.)
(ii)  `good_window`: in a good window the first half lands both paths in `K = {x ≥ φK}` (619 `maps_Sx`), keeping the
      ratio bound by (i); the second half contracts it, `R ↦ 1 + κ (R − 1)` (619 `window_contract`). The output is
      in `K`, so the ratio bound is also at most `1/φK²`.
(iii) `back_bound`: after `n` backward windows of which `c ≥ 1` are good, any two starts are within ratio bound
      `1 + κ^(c−1) (1/φK² − 1)`; positivity holds.
(iv)  `full`: with `ν(Gd) > 0`, almost every path has infinitely many good windows (second Borel–Cantelli).
      On those paths the count of good windows tends to infinity, so backward compositions are Cauchy and merge.
(v)   `stationary`, `unique`, `converge`: by stage 620, the window chain has a stationary law, it is the only
      stationary law of share vectors, and from every share vector the chain converges to it in law.

This closes the unbounded-gaps case left OPEN in stages 610 and 619, for i.i.d. windows. Dependence across windows
is not covered. Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter Finset

namespace GapStationary
open ShareDynamics ShareForgetting IntermittentContrib
open StationaryShares (shift)
open WindowStationary (run Tw Sx Kset φK κ WBounds)
open LetacGeneral (Zb Ψ Zb_succ')

variable {H : Type*} [Fintype H] [Nonempty H] {B : Type*}

/-- Bounds that every window satisfies. -/
structure GBounds (gW eW : B → ℕ → H → ℝ) (gmin G Dt : ℝ) : Prop where
  hgmin : 0 < gmin
  hg : ∀ b s h, gmin ≤ gW b s h
  hgG : ∀ b s h, gW b s h ≤ G
  he : ∀ b s h, 0 ≤ eW b s h
  hD : ∀ b s, ∑ k, gW b s k + ∑ k, eW b s k ≤ Dt

variable {gW eW : B → ℕ → H → ℝ} {gmin G ε Dt : ℝ} {L : ℕ}

/-! (i) Steps never increase the ratio bound. -/

omit [Fintype H] [Nonempty H] in
theorem weak_core {r a : H → ℝ} {R : ℝ} (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hlo : ∀ i, r i ≤ 1 → r i ≤ a i ∧ a i ≤ 1) (hhi : ∀ i, 1 ≤ r i → 1 ≤ a i ∧ a i ≤ r i)
    {k₁ k₂ : H} (h₁ : 1 ≤ r k₁) (h₂ : r k₂ ≤ 1) (hR : ∀ i j, r i / r j ≤ R) : ∀ i j, a i / a j ≤ R := by
  intro i j
  have hR1 : 1 ≤ R := by have := hR i i; rwa [div_self (hr i).ne'] at this
  rcases le_total (r i) 1 with hi | hi <;> rcases le_total (r j) 1 with hj | hj
  · -- a i ≤ 1, a j ≥ r j
    obtain ⟨-, hai⟩ := hlo i hi
    obtain ⟨haj, -⟩ := hlo j hj
    calc a i / a j ≤ 1 / a j := div_le_div_of_nonneg_right hai (ha j).le
      _ ≤ 1 / r j := div_le_div_of_nonneg_left zero_le_one (hr j) haj
      _ ≤ r k₁ / r j := div_le_div_of_nonneg_right h₁ (hr j).le
      _ ≤ R := hR k₁ j
  · obtain ⟨-, hai⟩ := hlo i hi
    obtain ⟨haj, -⟩ := hhi j hj
    calc a i / a j ≤ 1 := (div_le_one (ha j)).2 (hai.trans haj)
      _ ≤ R := hR1
  · obtain ⟨-, hai⟩ := hhi i hi
    obtain ⟨haj, -⟩ := hlo j hj
    calc a i / a j ≤ r i / a j := div_le_div_of_nonneg_right hai (ha j).le
      _ ≤ r i / r j := div_le_div_of_nonneg_left (hr i).le (hr j) haj
      _ ≤ R := hR i j
  · obtain ⟨-, hai⟩ := hhi i hi
    obtain ⟨haj, -⟩ := hhi j hj
    calc a i / a j ≤ r i / a j := div_le_div_of_nonneg_right hai (ha j).le
      _ ≤ r i / 1 := div_le_div_of_nonneg_left (hr i).le zero_lt_one haj
      _ ≤ r i / r k₂ := div_le_div_of_nonneg_left (hr i).le (hr k₂) h₂
      _ ≤ R := hR i k₂

theorem exists_ge {x z : H → ℝ} (hz : ∀ h, 0 < z h) (hx1 : ∑ k, x k = 1) (hz1 : ∑ k, z k = 1) :
    ∃ k, 1 ≤ x k / z k := by
  by_contra hno
  push Not at hno
  have hlt : ∀ k ∈ univ, x k < z k := fun k _ => by
    have := hno k
    rwa [div_lt_one (hz k)] at this
  have := Finset.sum_lt_sum_of_nonempty univ_nonempty hlt
  linarith

theorem exists_le {x z : H → ℝ} (_hx : ∀ h, 0 < x h) (hz : ∀ h, 0 < z h) (hx1 : ∑ k, x k = 1)
    (hz1 : ∑ k, z k = 1) : ∃ k, x k / z k ≤ 1 := by
  by_contra hno
  push Not at hno
  have hlt : ∀ k ∈ univ, z k < x k := fun k _ => by
    have := hno k
    rwa [one_lt_div (hz k)] at this
  have := Finset.sum_lt_sum_of_nonempty univ_nonempty hlt
  linarith

omit [Fintype H] [Nonempty H] in
theorem raw_pos {x g e : H → ℝ} (hx : ∀ h, 0 < x h) (hg : ∀ h, 0 < g h) (he : ∀ h, 0 ≤ e h) (h : H) :
    0 < raw x g e h := by
  unfold raw; nlinarith [mul_pos (hx h) (hg h), he h]

theorem next_pos' {x g e : H → ℝ} (hx : ∀ h, 0 < x h) (hg : ∀ h, 0 < g h) (he : ∀ h, 0 ≤ e h) (h : H) :
    0 < next x g e h := by
  unfold next
  exact div_pos (raw_pos hx hg he h) (sum_pos (fun k _ => raw_pos hx hg he k) univ_nonempty)

theorem next_ratio {x z g e : H → ℝ} (hx : ∀ h, 0 < x h) (hz : ∀ h, 0 < z h) (hg : ∀ h, 0 < g h)
    (he : ∀ h, 0 ≤ e h) (i j : H) :
    (next x g e i / next z g e i) / (next x g e j / next z g e j)
      = (raw x g e i / raw z g e i) / (raw x g e j / raw z g e j) := by
  have hSx : 0 < ∑ k, raw x g e k := sum_pos (fun k _ => raw_pos hx hg he k) univ_nonempty
  have hSz : 0 < ∑ k, raw z g e k := sum_pos (fun k _ => raw_pos hz hg he k) univ_nonempty
  have hxi := raw_pos hx hg he i
  have hxj := raw_pos hx hg he j
  have hzi := raw_pos hz hg he i
  have hzj := raw_pos hz hg he j
  unfold next
  field_simp

/-- (i) One step never increases the ratio bound. -/
theorem step_weak {x z g e : H → ℝ} (hx : ∀ h, 0 < x h) (hz : ∀ h, 0 < z h) (hx1 : ∑ k, x k = 1)
    (hz1 : ∑ k, z k = 1) (hg : ∀ h, 0 < g h) (he : ∀ h, 0 ≤ e h) {R : ℝ} (hR : Rb x z R) :
    Rb (next x g e) (next z g e) R := by
  intro i j
  rw [next_ratio hx hz hg he i j]
  obtain ⟨k₁, h₁⟩ := exists_ge hz hx1 hz1
  obtain ⟨k₂, h₂⟩ := exists_le hx hz hx1 hz1
  refine weak_core (r := fun h => x h / z h) (a := fun h => raw x g e h / raw z g e h)
    (fun h => div_pos (raw_pos hx hg he h) (raw_pos hz hg he h)) (fun h => div_pos (hx h) (hz h))
    (fun h hh => ?_) (fun h hh => ?_) h₁ h₂ hR i j
  · have hxz : x h ≤ z h := by rwa [div_le_one (hz h)] at hh
    have hzr := raw_pos hz hg he h
    refine ⟨?_, ?_⟩
    · show x h / z h ≤ raw x g e h / raw z g e h
      rw [div_le_div_iff₀ (hz h) hzr]
      unfold raw; nlinarith [he h, hg h]
    · show raw x g e h / raw z g e h ≤ 1
      rw [div_le_one hzr]
      unfold raw; nlinarith [hg h]
  · have hxz : z h ≤ x h := by rwa [le_div_iff₀ (hz h), one_mul] at hh
    have hzr := raw_pos hz hg he h
    refine ⟨?_, ?_⟩
    · show 1 ≤ raw x g e h / raw z g e h
      rw [le_div_iff₀ hzr, one_mul]
      unfold raw; nlinarith [hg h]
    · show raw x g e h / raw z g e h ≤ x h / z h
      rw [div_le_div_iff₀ hzr (hz h)]
      unfold raw; nlinarith [he h, hg h]

/-! Simplex and positivity along windows of any kind. -/

omit [Nonempty H] in
theorem step_simplex (gb : GBounds gW eW gmin G Dt) (b : B) (s : ℕ) {x : H → ℝ} (hx : x ∈ Sx) :
    next x (gW b s) (eW b s) ∈ Sx := by
  have hpos := raw_sum_pos hx.1 hx.2 (gb.he b s) gb.hgmin (gb.hg b s)
  refine ⟨fun h => ?_, shares_sum hpos⟩
  unfold next raw
  exact div_nonneg (by nlinarith [hx.1 h, gb.hgmin.le.trans (gb.hg b s h), gb.he b s h]) hpos.le

omit [Nonempty H] in
theorem run_simplex (gb : GBounds gW eW gmin G Dt) (b : B) {x : H → ℝ} (hx : x ∈ Sx) :
    ∀ s, run gW eW b s x ∈ Sx := by
  intro s
  induction s with
  | zero => exact hx
  | succ s ih => exact step_simplex gb b s ih

theorem run_pos (gb : GBounds gW eW gmin G Dt) (b : B) {x : H → ℝ} (hx : ∀ h, 0 < x h) :
    ∀ s h, 0 < run gW eW b s x h := by
  intro s
  induction s with
  | zero => exact hx
  | succ s ih =>
    exact next_pos' ih (fun h => gb.hgmin.trans_le (gb.hg b s h)) (gb.he b s)

/-- (i) A window of any kind never increases the ratio bound. -/
theorem run_weak (gb : GBounds gW eW gmin G Dt) (b : B) {x z : H → ℝ} (hx : x ∈ Sx) (hz : x ∈ Sx → z ∈ Sx)
    (hxp : ∀ h, 0 < x h) (hzp : ∀ h, 0 < z h) {R : ℝ} (hR : Rb x z R) :
    ∀ s, Rb (run gW eW b s x) (run gW eW b s z) R := by
  intro s
  induction s with
  | zero => exact hR
  | succ s ih =>
    exact step_weak (run_pos gb b hxp s) (run_pos gb b hzp s) (run_simplex gb b hx s).2
      (run_simplex gb b (hz hx) s).2 (fun h => gb.hgmin.trans_le (gb.hg b s h)) (gb.he b s) ih

omit [Nonempty H] in
theorem next_contOn (gb : GBounds gW eW gmin G Dt) (b : B) (s : ℕ) :
    ContinuousOn (fun x : H → ℝ => next x (gW b s) (eW b s)) Sx := by
  have hraw : ∀ h, Continuous fun x : H → ℝ => raw x (gW b s) (eW b s) h := fun h => by
    unfold raw
    exact ((continuous_apply h).mul continuous_const).add continuous_const
  have hsum : Continuous fun x : H → ℝ => ∑ k, raw x (gW b s) (eW b s) k :=
    continuous_finsetSum _ fun k _ => hraw k
  refine continuousOn_pi.2 fun h => ?_
  exact (hraw h).continuousOn.div hsum.continuousOn fun x hx =>
    (raw_sum_pos hx.1 hx.2 (gb.he b s) gb.hgmin (gb.hg b s)).ne'

omit [Nonempty H] in
theorem run_contOn (gb : GBounds gW eW gmin G Dt) (b : B) : ∀ s, ContinuousOn (run gW eW b s) Sx := by
  intro s
  induction s with
  | zero => exact continuousOn_id
  | succ s ih => exact (next_contOn gb b s).comp ih fun x hx => run_simplex gb b hx s

omit [Nonempty H] in
theorem Sx_closed : IsClosed (Sx (H := H)) := by
  have h1 : IsClosed {x : H → ℝ | ∀ h, 0 ≤ x h} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)
  have h2 : IsClosed {x : H → ℝ | ∑ k, x k = 1} :=
    isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
  exact h1.inter h2

/-! Splitting a good window into halves. -/

omit [Nonempty H] in
theorem run_sub {B' : Type*} (π : B' → B) (b : B') (x : H → ℝ) :
    ∀ s, run (fun b s => gW (π b) s) (fun b s => eW (π b) s) b s x = run gW eW (π b) s x := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    show next (run (fun b s => gW (π b) s) (fun b s => eW (π b) s) b s x) (gW (π b) s) (eW (π b) s)
      = next (run gW eW (π b) s x) (gW (π b) s) (eW (π b) s)
    rw [ih]

omit [Nonempty H] in
theorem run_add (b : B) (x : H → ℝ) :
    ∀ s, run gW eW b (L + s) x = run (fun b s => gW b (L + s)) (fun b s => eW b (L + s)) b s (run gW eW b L x) := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    show next (run gW eW b (L + s) x) (gW b (L + s)) (eW b (L + s))
      = next (run (fun b s => gW b (L + s)) (fun b s => eW b (L + s)) b s (run gW eW b L x))
          (gW b (L + s)) (eW b (L + s))
    rw [ih]

variable (Gd : Set B)

/-- Good windows: every household contributes at least `ε` in each half. -/
def Good (eW : B → ℕ → H → ℝ) (L : ℕ) (ε : ℝ) : Prop :=
  ∀ b ∈ Gd, ∀ h, (∃ s, s < L ∧ ε ≤ eW b s h) ∧ (∃ s, s < L ∧ ε ≤ eW b (L + s) h)

variable {Gd}

omit [Nonempty H] in
theorem wb₁ (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) :
    WBounds (fun (b : Gd) s => gW b.1 s) (fun (b : Gd) s => eW b.1 s) L gmin G ε Dt where
  hgmin := gb.hgmin
  hg := fun b s h => gb.hg b.1 s h
  hgG := fun b s h => gb.hgG b.1 s h
  he := fun b s h => gb.he b.1 s h
  hD := fun b s => gb.hD b.1 s
  hε := hε
  hwin := fun b h => (hgood b.1 b.2 h).1

omit [Nonempty H] in
theorem wb₂ (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) :
    WBounds (fun (b : Gd) s => gW b.1 (L + s)) (fun (b : Gd) s => eW b.1 (L + s)) L gmin G ε Dt where
  hgmin := gb.hgmin
  hg := fun b _s h => gb.hg b.1 _ h
  hgG := fun b _s h => gb.hgG b.1 _ h
  he := fun b _s h => gb.he b.1 _ h
  hD := fun b _s => gb.hD b.1 _
  hε := hε
  hwin := fun b h => (hgood b.1 b.2 h).2

omit [Nonempty H] in
/-- A good window is its first half followed by its second half. -/
theorem good_split (b : Gd) (x : H → ℝ) :
    Tw gW eW (L + L) b.1 x
      = Tw (fun (b : Gd) s => gW b.1 (L + s)) (fun (b : Gd) s => eW b.1 (L + s)) L b
          (Tw (fun (b : Gd) s => gW b.1 s) (fun (b : Gd) s => eW b.1 s) L b x) := by
  unfold Tw
  rw [run_add (L := L) b.1 x L, run_sub Subtype.val b x L,
    run_sub (gW := fun b s => gW b (L + s)) (eW := fun b s => eW b (L + s)) Subtype.val b _ L]

/-- (ii) A good window: output in `K`, and the ratio bound contracts. -/
theorem good_window (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) {b : B}
    (hb : b ∈ Gd) {x z : H → ℝ} (hx : x ∈ Sx) (hz : z ∈ Sx) :
    Tw gW eW (L + L) b x ∈ Kset (φK gmin ε Dt L) ∧ Tw gW eW (L + L) b z ∈ Kset (φK gmin ε Dt L) ∧
      ((∀ h, 0 < x h) → (∀ h, 0 < z h) → ∀ R, Rb x z R →
        Rb (Tw gW eW (L + L) b x) (Tw gW eW (L + L) b z) (1 + κ gmin G ε Dt L * (R - 1))) := by
  have : Nonempty Gd := ⟨⟨b, hb⟩⟩
  have w1 := wb₁ gb hε hgood
  have w2 := wb₂ gb hε hgood
  set b' : Gd := ⟨b, hb⟩
  have ex := good_split (gW := gW) (eW := eW) (L := L) b' x
  have ez := good_split (gW := gW) (eW := eW) (L := L) b' z
  have hx1 := WindowStationary.maps_Sx w1 b' hx
  have hz1 := WindowStationary.maps_Sx w1 b' hz
  have hφ := WindowStationary.φK_pos w1
  refine ⟨?_, ?_, fun hxp hzp R hR => ?_⟩
  · rw [ex]; exact WindowStationary.maps_Sx w2 b' (WindowStationary.K_sub hφ.le hx1)
  · rw [ez]; exact WindowStationary.maps_Sx w2 b' (WindowStationary.K_sub hφ.le hz1)
  · rw [ex, ez]
    have gb₁ : GBounds (fun (b : Gd) s => gW b.1 s) (fun (b : Gd) s => eW b.1 s) gmin G Dt :=
      ⟨gb.hgmin, fun b s h => gb.hg b.1 s h, fun b s h => gb.hgG b.1 s h, fun b s h => gb.he b.1 s h,
        fun b s => gb.hD b.1 s⟩
    have hR1 : Rb (Tw (fun (b : Gd) s => gW b.1 s) (fun (b : Gd) s => eW b.1 s) L b' x)
        (Tw (fun (b : Gd) s => gW b.1 s) (fun (b : Gd) s => eW b.1 s) L b' z) R :=
      run_weak gb₁ b' hx (fun _ => hz) hxp hzp hR L
    exact WindowStationary.window_contract w2 b' hx1 hz1 hR1

/-! (iii) Counting good windows along the backward composition. -/

open Classical in
/-- Number of good windows among the first `n`. -/
def cnt (Gd : Set B) : ℕ → (ℕ → B) → ℕ
  | 0, _ => 0
  | n + 1, ω => (if ω 0 ∈ Gd then 1 else 0) + cnt Gd n (shift ω)

open Classical in
theorem cnt_succ' (n : ℕ) (ω : ℕ → B) : cnt Gd (n + 1) ω = cnt Gd n ω + (if ω n ∈ Gd then 1 else 0) := by
  induction n generalizing ω with
  | zero => simp [cnt]
  | succ n ih =>
    show (if ω 0 ∈ Gd then 1 else 0) + cnt Gd (n + 1) (shift ω)
      = ((if ω 0 ∈ Gd then 1 else 0) + cnt Gd n (shift ω)) + (if ω (n + 1) ∈ Gd then 1 else 0)
    rw [ih (shift ω)]
    show _ + (cnt Gd n (shift ω) + (if ω (n + 1) ∈ Gd then 1 else 0)) = _
    ring

theorem cnt_mono (ω : ℕ → B) : Monotone fun n => cnt Gd n ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [cnt_succ']
  exact Nat.le_add_right _ _

theorem cnt_good {ω : ℕ → B} {k : ℕ} (hk : ω k ∈ Gd) : cnt Gd k ω + 1 ≤ cnt Gd (k + 1) ω := by
  classical
  rw [cnt_succ', ite_eq_left hk]

/-- The constant of the reset bound. -/
def C0 (gmin ε Dt : ℝ) (L : ℕ) : ℝ := 1 / φK gmin ε Dt L ^ 2 - 1

omit [Nonempty H] in
theorem Zb_simplex (gb : GBounds gW eW gmin G Dt) {x : H → ℝ} (hx : x ∈ Sx) :
    ∀ n ω, Zb (Tw gW eW (L + L)) n ω x ∈ Sx := by
  intro n
  induction n with
  | zero => intro ω; exact hx
  | succ n ih => intro ω; exact run_simplex gb _ (ih (shift ω)) _

/-- (iii) The backward ratio bound. -/
theorem back_bound (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) :
    ∀ n (ω : ℕ → B) (x z : H → ℝ), x ∈ Sx → z ∈ Sx → 1 ≤ cnt Gd n ω →
      (∀ h, 0 < Zb (Tw gW eW (L + L)) n ω x h) ∧ (∀ h, 0 < Zb (Tw gW eW (L + L)) n ω z h) ∧
      Rb (Zb (Tw gW eW (L + L)) n ω x) (Zb (Tw gW eW (L + L)) n ω z)
        (1 + κ gmin G ε Dt L ^ (cnt Gd n ω - 1) * C0 gmin ε Dt L) := by
  classical
  intro n
  induction n with
  | zero => intro ω x z _ _ h; simp [cnt] at h
  | succ n ih =>
    intro ω x z hx hz hc
    set x' := Zb (Tw gW eW (L + L)) n (shift ω) x
    set z' := Zb (Tw gW eW (L + L)) n (shift ω) z
    have hx' : x' ∈ Sx := Zb_simplex gb hx n (shift ω)
    have hz' : z' ∈ Sx := Zb_simplex gb hz n (shift ω)
    have ex : Zb (Tw gW eW (L + L)) (n + 1) ω x = Tw gW eW (L + L) (ω 0) x' := rfl
    have ez : Zb (Tw gW eW (L + L)) (n + 1) ω z = Tw gW eW (L + L) (ω 0) z' := rfl
    have hcs : cnt Gd (n + 1) ω = (if ω 0 ∈ Gd then 1 else 0) + cnt Gd n (shift ω) := rfl
    rw [ex, ez]
    by_cases h0 : ω 0 ∈ Gd
    · rw [ite_eq_left h0] at hcs
      obtain ⟨hKx, hKz, hcon⟩ := good_window gb hε hgood h0 hx' hz'
      have : Nonempty Gd := ⟨⟨ω 0, h0⟩⟩
      have hφ := WindowStationary.φK_pos (wb₁ gb hε hgood)
      have hpx : ∀ h, 0 < Tw gW eW (L + L) (ω 0) x' h := fun h => hφ.trans_le (hKx.1 h)
      have hpz : ∀ h, 0 < Tw gW eW (L + L) (ω 0) z' h := fun h => hφ.trans_le (hKz.1 h)
      refine ⟨hpx, hpz, ?_⟩
      rcases Nat.eq_zero_or_pos (cnt Gd n (shift ω)) with hc0 | hc0
      · rw [hcs, hc0]
        have e : (1 : ℝ) + κ gmin G ε Dt L ^ (1 + 0 - 1) * C0 gmin ε Dt L = 1 / φK gmin ε Dt L ^ 2 := by
          simp [C0]
        rw [e]
        exact StationaryShares.Rb_floor hφ hKx.1 hKz.1 hKx.2 hKz.2
      · obtain ⟨hpx', hpz', hR⟩ := ih (shift ω) x z hx hz hc0
        have hR' := hcon hpx' hpz' _ hR
        have e : 1 + κ gmin G ε Dt L * ((1 + κ gmin G ε Dt L ^ (cnt Gd n (shift ω) - 1) * C0 gmin ε Dt L) - 1)
            = 1 + κ gmin G ε Dt L ^ (cnt Gd (n + 1) ω - 1) * C0 gmin ε Dt L := by
          rw [hcs, show 1 + cnt Gd n (shift ω) - 1 = (cnt Gd n (shift ω) - 1) + 1 by omega, pow_succ]
          ring
        rw [e] at hR'
        exact hR'
    · rw [ite_eq_right h0, Nat.zero_add] at hcs
      have hc' : 1 ≤ cnt Gd n (shift ω) := hcs ▸ hc
      obtain ⟨hpx', hpz', hR⟩ := ih (shift ω) x z hx hz hc'
      have hw := run_weak gb (ω 0) hx' (fun _ => hz') hpx' hpz' hR (L + L)
      refine ⟨run_pos gb (ω 0) hpx' (L + L), run_pos gb (ω 0) hpz' (L + L), ?_⟩
      rw [hcs]
      exact hw

/-- (iii) In distance. -/
theorem back_dist (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    {n : ℕ} {ω : ℕ → B} {x z : H → ℝ} (hx : x ∈ Sx) (hz : z ∈ Sx) (hc : 1 ≤ cnt Gd n ω) :
    dist (Zb (Tw gW eW (L + L)) n ω x) (Zb (Tw gW eW (L + L)) n ω z)
      ≤ κ gmin G ε Dt L ^ (cnt Gd n ω - 1) * C0 gmin ε Dt L := by
  obtain ⟨hpx, hpz, hR⟩ := back_bound gb hε hgood n ω x z hx hz hc
  have hcl := fun h => close hpx hpz (Zb_simplex gb hx n ω).2 (Zb_simplex gb hz n ω).2 hR h
  have hr : 0 ≤ κ gmin G ε Dt L ^ (cnt Gd n ω - 1) * C0 gmin ε Dt L := by
    have := (abs_nonneg _).trans (hcl (Classical.arbitrary H))
    linarith
  rw [dist_pi_le_iff hr]
  intro h
  rw [Real.dist_eq]
  linarith [hcl h]

omit [Nonempty H] in
/-- Later backward compositions are earlier ones applied to another share vector. -/
theorem Zb_later (gb : GBounds gW eW gmin G Dt) (n : ℕ) (ω : ℕ → B) :
    ∀ j, ∀ x ∈ Sx, ∃ y ∈ Sx, Zb (Tw gW eW (L + L)) (n + j) ω x = Zb (Tw gW eW (L + L)) n ω y := by
  intro j
  induction j with
  | zero => intro x hx; exact ⟨x, hx, rfl⟩
  | succ j ih =>
    intro x hx
    obtain ⟨y, hy, e⟩ := ih _ (run_simplex gb (ω (n + j)) hx (L + L))
    refine ⟨y, hy, ?_⟩
    rw [← e, show n + (j + 1) = n + j + 1 by ring]
    exact Zb_succ' _ (n + j) ω x

/-! (iv) Infinitely many good windows. -/

/-- Paths with infinitely many good windows. -/
def Ω₀ (Gd : Set B) : Set (ℕ → B) := limsup (fun k => {ω : ℕ → B | ω k ∈ Gd}) atTop

theorem mem_Ω₀ {ω : ℕ → B} : ω ∈ Ω₀ Gd ↔ ∀ a, ∃ b, a ≤ b ∧ ω b ∈ Gd := by
  unfold Ω₀
  rw [Filter.mem_limsup_iff_frequently_mem, frequently_atTop]
  rfl

theorem shift_Ω₀ {ω : ℕ → B} (hω : ω ∈ Ω₀ Gd) : shift ω ∈ Ω₀ Gd := by
  rw [mem_Ω₀] at hω ⊢
  intro a
  obtain ⟨b, hb, hg⟩ := hω (a + 1)
  refine ⟨b - 1, by omega, ?_⟩
  show ω (b - 1 + 1) ∈ Gd
  rwa [show b - 1 + 1 = b by omega]

theorem cnt_tendsto {ω : ℕ → B} (hω : ω ∈ Ω₀ Gd) : Tendsto (fun n => cnt Gd n ω) atTop atTop := by
  rw [mem_Ω₀] at hω
  have hub : ∀ M, ∃ n, M ≤ cnt Gd n ω := by
    intro M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hg⟩ := hω n
      exact ⟨k + 1, by
        have h1 : cnt Gd n ω ≤ cnt Gd k ω := cnt_mono (Gd := Gd) ω hk
        have := cnt_good hg; omega⟩
  refine tendsto_atTop_atTop.2 fun M => ?_
  obtain ⟨n, hn⟩ := hub M
  exact ⟨n, fun m hm => hn.trans (cnt_mono ω hm)⟩

theorem κC_tendsto (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty) :
    Tendsto (fun k : ℕ => κ gmin G ε Dt L ^ k * C0 gmin ε Dt L) atTop (𝓝 0) := by
  have : Nonempty Gd := hne.to_subtype
  obtain ⟨h0, h1⟩ := WindowStationary.κ_bounds (wb₁ gb hε hgood)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (C0 gmin ε Dt L)

/-- (iv) On paths with infinitely many good windows, backward compositions are Cauchy and merge. -/
theorem aeContracting (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hne : Gd.Nonempty) : LetacAe.AeContracting (Tw gW eW (L + L)) Sx (Ω₀ Gd) where
  closed := Sx_closed
  maps := fun b x hx => run_simplex gb b hx (L + L)
  cont := fun b => run_contOn gb b (L + L)
  shiftΩ := fun ω hω => shift_Ω₀ hω
  cauchy := fun ω hω x hx => by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    have hev := (tendsto_order.1 (κC_tendsto gb hε hgood hne)).2 δ hδ
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((cnt_tendsto hω).eventually_ge_atTop (M + 1))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨y, hy, e⟩ := Zb_later gb N ω (n - N) x hx
    rw [show N + (n - N) = n by omega] at e
    rw [e]
    have hc : M + 1 ≤ cnt Gd N ω := hN N le_rfl
    exact (back_dist gb hε hgood hy hx (by omega)).trans_lt (hM _ (by omega))
  merge := fun ω hω x hx y hy => by
    have hct := cnt_tendsto hω
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      ((κC_tendsto gb hε hgood hne).comp ((tendsto_sub_atTop_nat 1).comp hct))
    filter_upwards [hct.eventually_ge_atTop 1] with n hn
    exact back_dist gb hε hgood hx hy hn

variable [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

theorem Ω₀_measurable (hGd : MeasurableSet Gd) : MeasurableSet (Ω₀ Gd) := by
  unfold Ω₀
  rw [limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply i hGd

/-- (iv) Almost every path has infinitely many good windows (second Borel–Cantelli). -/
theorem full (hGd : MeasurableSet Gd) (hp : ν Gd ≠ 0) : ∀ᵐ ω ∂(μ∞), ω ∈ Ω₀ Gd := by
  have hsm : ∀ k, MeasurableSet {ω : ℕ → B | ω k ∈ Gd} := fun k => measurable_pi_apply k hGd
  have hI : iIndep (fun i => MeasurableSpace.comap (fun ω : ℕ → B => ω i) inferInstance) (μ∞) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id)
  have hind : iIndepSet (fun k => {ω : ℕ → B | ω k ∈ Gd}) (μ∞) :=
    (iIndepSet_iff_meas_biInter hsm).2 fun S => hI.meas_biInter fun i _ => ⟨Gd, hGd, rfl⟩
  have hk : ∀ k, (μ∞) {ω : ℕ → B | ω k ∈ Gd} = ν Gd := fun k => by
    have := Measure.map_apply (μ := μ∞) (measurable_pi_apply k) hGd
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => ν) k] at this
    exact this.symm
  have hsum : ∑' k, (μ∞) {ω : ℕ → B | ω k ∈ Gd} = ∞ := by
    simp_rw [hk]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp
  have h1 := measure_limsup_eq_one hsm hind hsum
  exact (mem_ae_iff_prob_eq_one (Ω₀_measurable hGd)).2 h1

/-! (v) Stationary law, uniqueness, convergence in law. -/

omit [Nonempty H] in
theorem T_measurable
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s)) :
    Measurable (Ψ (Tw gW eW (L + L))) :=
  WindowStationary.Tw_measurable hΦ

/-- (v) The window chain has a stationary law. -/
theorem stationary (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hGd : MeasurableSet Gd) (hp : ν Gd ≠ 0)
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Sx) :
    (μ∞).map (LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀)
      = (ν.prod ((μ∞).map (LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀))).map (Ψ (Tw gW eW (L + L))) :=
  LetacAe.stationary ν (aeContracting gb hε hgood (nonempty_of_measure_ne_zero hp)) (Ω₀_measurable hGd)
    (full ν hGd hp) (T_measurable hΦ) hx₀

/-- (v) It is the only stationary law of share vectors. -/
theorem unique (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hGd : MeasurableSet Gd) (hp : ν Gd ≠ 0)
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Sx) {π' : Measure (H → ℝ)} [IsProbabilityMeasure π']
    (hst : π' = (ν.prod π').map (Ψ (Tw gW eW (L + L)))) (hsupp : ∀ᵐ y ∂π', y ∈ Sx) :
    π' = (μ∞).map (LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀) :=
  LetacAe.unique ν (aeContracting gb hε hgood (nonempty_of_measure_ne_zero hp)) (Ω₀_measurable hGd)
    (full ν hGd hp) (T_measurable hΦ) hx₀ hst hsupp

/-- (v) Convergence in law from every share vector. -/
theorem converge (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hGd : MeasurableSet Gd) (hp : ν Gd ≠ 0)
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Sx) {x : H → ℝ} (hx : x ∈ Sx) (f : (H → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (LetacGeneral.X (Tw gW eW (L + L)) n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀)))) :=
  LetacAe.converge ν (aeContracting gb hε hgood (nonempty_of_measure_ne_zero hp)) (Ω₀_measurable hGd)
    (full ν hGd hp) (T_measurable hΦ) hx₀ hx f

end GapStationary

end

#print axioms GapStationary.step_weak
#print axioms GapStationary.back_bound
#print axioms GapStationary.full
#print axioms GapStationary.stationary
#print axioms GapStationary.unique
#print axioms GapStationary.converge
