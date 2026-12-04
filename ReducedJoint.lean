import ReducedBox

/-! Stage 800 (draft, part 5): the reduced date equilibrium is continuous jointly in the date primitives
`(θ, K, c, π, R)` and in `(y, S)` (G1 with moving primitives).

(i)   `ubox`: under scalar bounds on the primitives and on `(y, S)`, every equilibrium lies in one outcome box.
(ii)  `contOn_compact`: on any compact set of primitives and parameters satisfying those bounds, the reduced
      equilibrium is continuous (closed graph in a compact range, 651).
(iii) `joint_cont`: it is continuous on all admissible points: `θ, K, π > 0`, `Σ π = 1`, `R ≥ 0`, every issue
      pays in some state, `y, S > 0`. -/
noncomputable section
open scoped BigOperators
open Set Finset Topology
open scoped Classical

namespace ReducedJoint
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop MultiIssueUnique ReducedContinuity
  EquilibriumContinuity NegishiHetero ReducedGraph ReducedBox

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Date primitives `(θ, K, c, π, R)`. -/
abbrev Pm (Sx J Hh : Type*) := (J → ℝ) × (J → ℝ) × (J → ℝ) × (Hh → Sx → ℝ) × (Sx → J → ℝ)

/-- Primitives and `(y, S)`. -/
abbrev Zp (Sx J Hh : Type*) := Pm Sx J Hh × ((Hh → ℝ) × (Hh → ℝ))

/-- Outcomes: weights, prices, holdings. -/
abbrev Xo (J Hh : Type*) := (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)

/-- Admissible primitives. -/
def POk (m : Pm Sx J Hh) : Prop :=
  (∀ j, 0 < m.1 j) ∧ (∀ j, 0 < m.2.1 j) ∧ (∀ h s, 0 < m.2.2.2.1 h s) ∧ (∀ h, ∑ s, m.2.2.2.1 h s = 1) ∧
    (∀ s j, 0 ≤ m.2.2.2.2 s j) ∧ ∀ j, ∃ s, 0 < m.2.2.2.2 s j

/-- Admissible points. -/
def Dom : Set (Zp Sx J Hh) := {z | POk z.1 ∧ (∀ h, 0 < z.2.1 h) ∧ ∀ h, 0 < z.2.2 h}

/-- The reduced equilibrium as a function of primitives and `(y, S)`. -/
def redJ (z : Zp Sx J Hh) : (Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ) :=
  red z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2

/-- Scalar bounds on primitives and parameters. -/
def Bd (θl Kl Kh ch Rh rl yl yh Sl Sh : ℝ) (z : Zp Sx J Hh) : Prop :=
  (∀ j, θl ≤ z.1.1 j) ∧ (∀ j, Kl ≤ z.1.2.1 j ∧ z.1.2.1 j ≤ Kh) ∧ (∀ j, z.1.2.2.1 j ≤ ch) ∧
    (∀ h s, 0 < z.1.2.2.2.1 h s) ∧ (∀ h, ∑ s, z.1.2.2.2.1 h s = 1) ∧
    (∀ s j, 0 ≤ z.1.2.2.2.2 s j ∧ z.1.2.2.2.2 s j ≤ Rh) ∧
    (∀ h j, rl ≤ ∑ s, z.1.2.2.2.1 h s * z.1.2.2.2.2 s j) ∧
    (∀ h, yl ≤ z.2.1 h ∧ z.2.1 h ≤ yh) ∧ ∀ h, Sl ≤ z.2.2 h ∧ z.2.2 h ≤ Sh

/-- Common price ceiling. -/
def Qh (Hh : Type*) [Fintype Hh] (θl Kl Kh ch Sh : ℝ) : ℝ := max (ch + Kh / θl) (Fintype.card Hh * Sh / Kl)

/-- Lower outcome corner. -/
def XL (Sl rl Rh Kh yh : ℝ) : Xo J Hh :=
  (fun _ => Sl, fun _ => Sl * (rl / (Fintype.card J * (Rh * Kh) + yh)), 0)

/-- Upper outcome corner. -/
def XH (θl Kl Kh ch Rh rl yh Sh : ℝ) : Xo J Hh :=
  (fun _ => Qh Hh θl Kl Kh ch Sh * (Fintype.card Sx * (Fintype.card J * (Rh * Kh)) + yh) / rl,
    fun _ => Qh Hh θl Kl Kh ch Sh, fun _ _ => Kh)

theorem pay_of_pos {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} {h : Hh} {j : J}
    (hp : 0 < ∑ s, π h s * R s j) : ∃ s, 0 < R s j := by
  by_contra hn
  push_neg at hn
  have : ∑ s, π h s * R s j ≤ 0 := sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hπ h s).le (hn s)
  linarith

/-- (i) One outcome box under scalar bounds. -/
theorem ubox [Nonempty Sx] [Nonempty Hh] {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ}
    {y S : Hh → ℝ} {x : Xo J Hh} {θl Kl Kh ch Rh rl yl yh Sl Sh : ℝ}
    (hθl : 0 < θl) (hθ : ∀ j, θl ≤ θ j) (hKl : 0 < Kl) (hK : ∀ j, Kl ≤ K j ∧ K j ≤ Kh)
    (hc : ∀ j, c j ≤ ch) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hR : ∀ s j, 0 ≤ R s j ∧ R s j ≤ Rh) (hrl : 0 < rl) (hr : ∀ h j, rl ≤ ∑ s, π h s * R s j)
    (hyl : 0 < yl) (hy : ∀ h, yl ≤ y h ∧ y h ≤ yh) (hSl : 0 < Sl) (hS : ∀ h, Sl ≤ S h ∧ S h ≤ Sh)
    (hRh : 0 ≤ Rh) (hKh : 0 ≤ Kh) (hx : IsEq θ K c π R y S x) :
    x ∈ Icc (XL Sl rl Rh Kh yh) (XH (Sx := Sx) θl Kl Kh ch Rh rl yh Sh) := by
  have hθp : ∀ j, 0 < θ j := fun j => hθl.trans_le (hθ j)
  have hKp : ∀ j, 0 < K j := fun j => hKl.trans_le (hK j).1
  have hR0 : ∀ s j, 0 ≤ R s j := fun s j => (hR s j).1
  have hyp : ∀ h, 0 < y h := fun h => hyl.trans_le (hy h).1
  have hSp : ∀ h, 0 < S h := fun h => hSl.trans_le (hS h).1
  set h0 := Classical.arbitrary Hh
  have hSh : 0 ≤ Sh := (hSp h0).le.trans (hS h0).2
  have hyh : 0 < yh := (hyp h0).trans_le (hy h0).2
  set WH := (Fintype.card J : ℝ) * (Rh * Kh)
  have hWH0 : 0 ≤ WH := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hRh hKh)
  have hWb : ∀ s, Wb R K s ≤ WH := fun s => by
    unfold Wb
    calc ∑ j, R s j * K j ≤ ∑ _j : J, Rh * Kh :=
          sum_le_sum fun j _ => mul_le_mul (hR s j).2 (hK j).2 (hKp j).le hRh
      _ = WH := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hWb0 : ∀ s, 0 ≤ Wb R K s := fun s => Wb_nonneg (fun j => (hKp j).le) hR0 s
  have hQ0 : 0 ≤ Qh Hh θl Kl Kh ch Sh :=
    le_max_of_le_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hSh) hKl.le)
  have hq : ∀ j, x.2.1 j ≤ Qh Hh θl Kl Kh ch Sh := by
    intro j
    refine (price_upper hθp hKp hx j).trans (max_le_max (add_le_add (hc j) ?_) ?_)
    · exact div_le_div₀ hKh (hK j).2 hθl (hθ j)
    · refine div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hSh) ?_ hKl (hK j).1
      calc ∑ h, S h ≤ ∑ _h : Hh, Sh := sum_le_sum fun h _ => (hS h).2
        _ = Fintype.card Hh * Sh := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hql : ∀ j, Sl * (rl / (Fintype.card J * (Rh * Kh) + yh)) ≤ x.2.1 j := by
    intro j
    refine le_trans ?_ (price_lower hπ hπ1 hR0 hyp hx h0 j)
    have hD : 0 < WH + yh := by linarith
    have e : rl / (WH + yh) ≤ ∑ s, π h0 s * R s j / (Wb R K s + y h0) :=
      calc rl / (WH + yh) ≤ (∑ s, π h0 s * R s j) / (WH + yh) := div_le_div_of_nonneg_right (hr h0 j) hD.le
        _ = ∑ s, π h0 s * R s j / (WH + yh) := by rw [sum_div]
        _ ≤ ∑ s, π h0 s * R s j / (Wb R K s + y h0) := sum_le_sum fun s _ =>
          div_le_div_of_nonneg_left (mul_nonneg (hπ h0 s).le (hR0 s j)) (by linarith [hWb0 s, hyp h0])
            (by linarith [hWb s, (hy h0).2])
    exact mul_le_mul (hS h0).1 e (div_nonneg hrl.le hD.le) (hSp h0).le
  have hwl : ∀ h, Sl ≤ x.1 h := fun h => (hS h).1.trans (weight_ge hπ hπ1 hR0 hyp hx h).1
  have hwu : ∀ h, x.1 h ≤ Qh Hh θl Kl Kh ch Sh * (Fintype.card Sx * WH + yh) / rl := by
    intro h
    refine (weight_upper hπ hπ1 hR0 hyp hx h hq hrl (hr h) (hSp h)).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ (hy h).2) hQ0) hrl.le
    calc ∑ s, Wb R K s ≤ ∑ _s : Sx, WH := sum_le_sum fun s _ => hWb s
      _ = Fintype.card Sx * WH := by rw [sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨-, ⟨hu, hKu⟩, -⟩ := hx
  have huu : ∀ h j, x.2.2 h j ≤ Kh := fun h j =>
    ((single_le_sum (f := fun h => x.2.2 h j) (fun h _ => hu h j) (mem_univ h)).trans (hKu j)).trans (hK j).2
  exact ⟨Prod.le_def.2 ⟨fun h => hwl h, Prod.le_def.2 ⟨fun j => hql j, fun h j => hu h j⟩⟩,
    Prod.le_def.2 ⟨fun h => hwu h, Prod.le_def.2 ⟨fun j => hq j, fun h j => huu h j⟩⟩⟩

/-- Reserve price, continuous jointly where wealth is positive. -/
theorem resvJ {T : Type*} [TopologicalSpace T] {s0 : Set T} {π : T → Sx → ℝ} {R : T → Sx → J → ℝ}
    {w y : T → ℝ} {u : T → J → ℝ} (hπ : Continuous π) (hR : Continuous R) (hw : Continuous w)
    (hy : Continuous y) (hu : Continuous u)
    (hs : ∀ t ∈ s0, 0 < y t ∧ (∀ s j, 0 ≤ R t s j) ∧ ∀ j, 0 ≤ u t j) (j : J) :
    ContinuousOn (fun t => resvY (π t) (R t) (w t) (y t) (u t) j) s0 := by
  unfold resvY W
  refine hw.continuousOn.mul (continuousOn_finsetSum _ fun s _ =>
    ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
      fun t ht => ?_)
  obtain ⟨h1, h2, h3⟩ := hs t ht
  exact (add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => mul_nonneg (h2 s i) (h3 i)) h1).ne'

/-- The joint equilibrium condition. -/
def CondJ (w : Zp Sx J Hh × Xo J Hh) : Prop :=
  Cond w.1.1.1 w.1.1.2.1 w.1.1.2.2.1 w.1.1.2.2.2.1 w.1.1.2.2.2.2 (w.1.2, w.2)

theorem closedJ {N : Set (Zp Sx J Hh)} (hN : IsClosed N) (lo hi : Xo J Hh) (hlo : lo.2.2 = 0)
    (hpos : ∀ z ∈ N, (∀ h, 0 < z.2.1 h) ∧ ∀ s j, 0 ≤ z.1.2.2.2.2 s j) :
    IsClosed {w : Zp Sx J Hh × Xo J Hh | w ∈ N ×ˢ Icc lo hi ∧ CondJ w} := by
  have hs : IsClosed (N ×ˢ Icc lo hi) := hN.prod isClosed_Icc
  have pos : ∀ w ∈ N ×ˢ Icc lo hi,
      0 < w.1.2.1 h ∧ (∀ s j, 0 ≤ w.1.1.2.2.2.2 s j) ∧ ∀ j, 0 ≤ w.2.2.2 h j := by
    intro w hw
    have a := Prod.le_def.1 (Prod.le_def.1 hw.2.1).2
    refine ⟨(hpos w.1 hw.1).1 h, (hpos w.1 hw.1).2, fun j => ?_⟩
    have := a.2 h j
    rw [hlo] at this
    exact this
  have pos' : ∀ (h : Hh), ∀ w ∈ N ×ˢ Icc lo hi,
      0 < w.1.2.1 h ∧ (∀ s j, 0 ≤ w.1.1.2.2.2.2 s j) ∧ ∀ j, 0 ≤ w.2.2.2 h j := fun h => pos (h := h)
  have rc : ∀ i : Hh × J, ContinuousOn (fun w : Zp Sx J Hh × Xo J Hh =>
      resvY (w.1.1.2.2.2.1 i.1) w.1.1.2.2.2.2 (w.2.1 i.1) (w.1.2.1 i.1) (w.2.2.2 i.1) i.2) (N ×ˢ Icc lo hi) :=
    fun i => resvJ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (pos' i.1) i.2
  have c3 := closed_on hs (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (i : Hh × J) (w : Zp Sx J Hh × Xo J Hh) =>
      w.2.2.1 i.2 - resvY (w.1.1.2.2.2.1 i.1) w.1.1.2.2.2.2 (w.2.1 i.1) (w.1.2.1 i.1) (w.2.2.2 i.1) i.2)
    (fun i => by beta_reduce; exact ContinuousOn.sub (by fun_prop) (rc i))
  have c4 := closed_on c3 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (i : Hh × J) (w : Zp Sx J Hh × Xo J Hh) =>
      w.2.2.2 i.1 i.2 * (w.2.2.1 i.2 -
        resvY (w.1.1.2.2.2.1 i.1) w.1.1.2.2.2.2 (w.2.1 i.1) (w.1.2.1 i.1) (w.2.2.2 i.1) i.2))
    (fun i => by
      beta_reduce
      exact ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (by fun_prop) ((rc i).mono fun w hw => hw.1)))
  have c1 := closed_on c4 (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (i : Hh × J) (w : Zp Sx J Hh × Xo J Hh) => w.2.2.2 i.1 i.2) (fun i => by beta_reduce; fun_prop)
  have c2 := closed_on c1 (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (j : J) (w : Zp Sx J Hh × Xo J Hh) => w.1.1.2.1 j - ∑ h, w.2.2.2 h j)
    (fun j => by beta_reduce; fun_prop)
  have c5 := closed_on c2 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (j : J) (w : Zp Sx J Hh × Xo J Hh) =>
      ∑ h, w.2.2.2 h j - supplyC (w.1.1.1 j) (w.1.1.2.1 j) (w.1.1.2.2.1 j) (w.2.2.1 j))
    (fun j => by beta_reduce; unfold supplyC; fun_prop)
  have c6 := closed_on c5 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (h : Hh) (w : Zp Sx J Hh × Xo J Hh) => ∑ j, w.2.2.1 j * w.2.2.2 h j - w.1.2.2 h)
    (fun h => by beta_reduce; fun_prop)
  convert c6 using 1
  ext w
  simp only [CondJ, Cond, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

theorem red_jcont : Continuous fun q : (Sx → J → ℝ) × Xo J Hh => Red q.1 q.2 := by
  unfold Red W
  fun_prop

/-- (ii) Continuity on a compact set of bounded admissible points. -/
theorem contOn_compact [Nonempty Sx] [Nonempty J] [Nonempty Hh] {N : Set (Zp Sx J Hh)} (hNc : IsCompact N)
    {θl Kl Kh ch Rh rl yl yh Sl Sh : ℝ} (hθl : 0 < θl) (hKl : 0 < Kl) (hrl : 0 < rl) (hyl : 0 < yl)
    (hSl : 0 < Sl) (hRh : 0 ≤ Rh) (hKh : 0 ≤ Kh) (hyh : 0 < yh)
    (hN : ∀ z ∈ N, Bd θl Kl Kh ch Rh rl yl yh Sl Sh z) :
    ContinuousOn (redJ (Sx := Sx) (J := J) (Hh := Hh)) N := by
  set lo : Xo J Hh := XL Sl rl Rh Kh yh
  set hi : Xo J Hh := XH (Sx := Sx) θl Kl Kh ch Rh rl yh Sh
  set E := {w : Zp Sx J Hh × Xo J Hh | w ∈ N ×ˢ Icc lo hi ∧ CondJ w}
  have hql : 0 < Sl * (rl / (Fintype.card J * (Rh * Kh) + yh)) :=
    mul_pos hSl (div_pos hrl (by positivity))
  -- data at a point of `N`
  have dat : ∀ z ∈ N, (∀ j, 0 < z.1.1 j) ∧ (∀ j, 0 < z.1.2.1 j) ∧ (∀ h s, 0 < z.1.2.2.2.1 h s) ∧
      (∀ h, ∑ s, z.1.2.2.2.1 h s = 1) ∧ (∀ s j, 0 ≤ z.1.2.2.2.2 s j) ∧ (∀ j, ∃ s, 0 < z.1.2.2.2.2 s j) ∧
      (∀ h, 0 < z.2.1 h) ∧ ∀ h, 0 < z.2.2 h := by
    intro z hz
    obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9⟩ := hN z hz
    exact ⟨fun j => hθl.trans_le (h1 j), fun j => hKl.trans_le (h2 j).1, h4, h5, fun s j => (h6 s j).1,
      fun j => pay_of_pos h4 (hrl.trans_le (h7 (Classical.arbitrary Hh) j)),
      fun h => hyl.trans_le (h8 h).1, fun h => hSl.trans_le (h9 h).1⟩
  have inbox : ∀ z ∈ N, ∀ x, IsEq z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 z.2.2 x →
      x ∈ Icc lo hi := by
    intro z hz x hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN z hz
    exact ubox hθl h1 hKl h2 h3 h4 h5 h6 hrl h7 hyl h8 hSl h9 hRh hKh hx
  have boxpos : ∀ x ∈ Icc lo hi, (∀ h, 0 < x.1 h) ∧ ∀ j, 0 < x.2.1 j := by
    intro x hx
    have a := Prod.le_def.1 hx.1
    have b := Prod.le_def.1 a.2
    exact ⟨fun h => hSl.trans_le (a.1 h), fun j => hql.trans_le (b.1 j)⟩
  have spec : ∀ z ∈ N, ∀ x, IsEq z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 z.2.2 x →
      Red z.1.2.2.2.2 x = redJ z := by
    intro z hz x hx
    obtain ⟨d1, -, d3, -, d5, -, d7, d8⟩ := dat z hz
    exact red_spec d1 d3 d5 (τ := z.2) d7 d8 hx
  have ex : ∀ z ∈ N, ∃ x, IsEq z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 z.2.2 x := by
    intro z hz
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := dat z hz
    obtain ⟨w, q, u, hw, hF, hq, hle, heq, hcl, hb⟩ := a3_hetero (c := z.1.2.2.1) d1 d2 d3 d4 d5 d6 d7 d8
    exact ⟨(w, q, u), hw, hF, hq, hle, heq, hcl, hb⟩
  have hNcl : IsClosed N := hNc.isClosed
  have hEc : IsCompact E := (hNc.prod isCompact_Icc).of_isClosed_subset
    (closedJ hNcl lo hi rfl fun z hz => ⟨(dat z hz).2.2.2.2.2.2.1, (dat z hz).2.2.2.2.1⟩) fun w hw => hw.1
  have key : Continuous (fun z : N => redJ (z : Zp Sx J Hh)) := by
    refine cont_of_unique
      (Eq := fun (z : N) (v : (Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) =>
        ∃ x, ((z : Zp Sx J Hh), x) ∈ E ∧ Red (z : Zp Sx J Hh).1.2.2.2.2 x = v)
      (f := fun z : N => redJ (z : Zp Sx J Hh))
      (K := (fun q : (Sx → J → ℝ) × Xo J Hh => Red q.1 q.2) '' (Icc 0 (fun _ _ => Rh) ×ˢ Icc lo hi)) ?_ ?_
      ((isCompact_Icc.prod isCompact_Icc).image red_jcont) ?_
    · have hI : IsClosed ((fun w : Zp Sx J Hh × Xo J Hh => (w.1, Red w.1.1.2.2.2.2 w.2)) '' E) :=
        (hEc.image (continuous_fst.prodMk
          (red_jcont.comp ((by fun_prop : Continuous fun w : Zp Sx J Hh × Xo J Hh =>
            (w.1.1.2.2.2.2, w.2)))))).isClosed
      have e : {p : N × ((Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) |
            ∃ x, ((p.1 : Zp Sx J Hh), x) ∈ E ∧ Red (p.1 : Zp Sx J Hh).1.2.2.2.2 x = p.2} =
          (fun p : N × ((Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) => ((p.1 : Zp Sx J Hh), p.2)) ⁻¹'
          ((fun w : Zp Sx J Hh × Xo J Hh => (w.1, Red w.1.1.2.2.2.2 w.2)) '' E) := by
        ext ⟨z, v⟩
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hx, hr⟩
          exact ⟨((z : Zp Sx J Hh), x), hx, rfl, hr⟩
        · rintro ⟨⟨a, b⟩, hq, ha, hb⟩
          subst ha
          exact ⟨b, hq, hb⟩
      rw [e]
      exact hI.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · intro z v
      constructor
      · rintro ⟨x, ⟨hB, hC⟩, rfl⟩
        obtain ⟨hw, hq⟩ := boxpos x hB.2
        exact spec z z.2 x ((cond_iff (p := ((z : Zp Sx J Hh).2, x)) hw hq).1 hC)
      · rintro rfl
        obtain ⟨x, hx⟩ := ex z z.2
        have hxb := inbox z z.2 x hx
        obtain ⟨hw, hq⟩ := boxpos x hxb
        exact ⟨x, ⟨⟨z.2, hxb⟩, (cond_iff (p := ((z : Zp Sx J Hh).2, x)) hw hq).2 hx⟩, spec z z.2 x hx⟩
    · intro z
      obtain ⟨x, hx⟩ := ex z z.2
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN z z.2
      refine ⟨((z : Zp Sx J Hh).1.2.2.2.2, x), ⟨?_, inbox z z.2 x hx⟩, spec z z.2 x hx⟩
      exact ⟨fun s j => (h6 s j).1, fun s j => (h6 s j).2⟩
  rw [continuousOn_iff_continuous_restrict]
  exact key

theorem ex_lower {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) : ∃ a, 0 < a ∧ ∀ i, a < f i := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨i0, hi0⟩ := Finite.exists_min f
    exact ⟨f i0 / 2, half_pos (hf i0), fun i => by linarith [hi0 i, hf i0]⟩

theorem ex_upper {ι : Type*} [Fintype ι] (f : ι → ℝ) : ∃ b, 0 ≤ b ∧ ∀ i, f i < b :=
  ⟨∑ i, |f i| + 1, by positivity, fun i => by
    have := single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg (f j)) (mem_univ i)
    linarith [le_abs_self (f i)]⟩

/-- (iii) G1 with moving primitives: the reduced equilibrium is continuous on all admissible points. -/
theorem joint_cont [Nonempty Sx] [Nonempty J] [Nonempty Hh] :
    ContinuousOn (redJ (Sx := Sx) (J := J) (Hh := Hh)) Dom := by
  intro z0 hz0
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, p7, p8⟩ := hz0
  obtain ⟨θl, hθl, eθ⟩ := ex_lower p1
  obtain ⟨Kl, hKl, eK⟩ := ex_lower p2
  obtain ⟨Kh, hKh, eK'⟩ := ex_upper z0.1.2.1
  obtain ⟨ch, -, ec⟩ := ex_upper z0.1.2.2.1
  obtain ⟨Rh, hRh, eR⟩ := ex_upper fun q : Sx × J => z0.1.2.2.2.2 q.1 q.2
  obtain ⟨πl, hπl, eπ⟩ := ex_lower (f := fun q : Hh × Sx => z0.1.2.2.2.1 q.1 q.2) fun q => p3 q.1 q.2
  obtain ⟨rl, hrl, er⟩ := ex_lower (f := fun q : Hh × J => ∑ s, z0.1.2.2.2.1 q.1 s * z0.1.2.2.2.2 s q.2)
    fun q => pay_pos p3 p5 p6 q.1 q.2
  obtain ⟨yl, hyl, ey⟩ := ex_lower p7
  obtain ⟨yh, -, ey'⟩ := ex_upper z0.2.1
  obtain ⟨Sl, hSl, eS⟩ := ex_lower p8
  obtain ⟨Sh, -, eS'⟩ := ex_upper z0.2.2
  have ev : ∀ᶠ z in 𝓝 z0, (∀ j, θl < z.1.1 j) ∧ (∀ j, Kl < z.1.2.1 j) ∧ (∀ j, z.1.2.1 j < Kh) ∧
      (∀ j, z.1.2.2.1 j < ch) ∧ (∀ q : Sx × J, z.1.2.2.2.2 q.1 q.2 < Rh) ∧
      (∀ q : Hh × Sx, πl < z.1.2.2.2.1 q.1 q.2) ∧
      (∀ q : Hh × J, rl < ∑ s, z.1.2.2.2.1 q.1 s * z.1.2.2.2.2 s q.2) ∧
      (∀ h, yl < z.2.1 h) ∧ (∀ h, z.2.1 h < yh) ∧ (∀ h, Sl < z.2.2 h) ∧ ∀ h, z.2.2 h < Sh := by
    refine (Filter.eventually_all.2 fun j => ?_).and ((Filter.eventually_all.2 fun j => ?_).and
      ((Filter.eventually_all.2 fun j => ?_).and ((Filter.eventually_all.2 fun j => ?_).and
      ((Filter.eventually_all.2 fun q => ?_).and ((Filter.eventually_all.2 fun q => ?_).and
      ((Filter.eventually_all.2 fun q => ?_).and ((Filter.eventually_all.2 fun h => ?_).and
      ((Filter.eventually_all.2 fun h => ?_).and ((Filter.eventually_all.2 fun h => ?_).and
      (Filter.eventually_all.2 fun h => ?_))))))))))
    · exact continuousAt_const.eventually_lt (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.1 j).continuousAt
        (eθ j)
    · exact continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.2.1 j).continuousAt (eK j)
    · exact (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.2.1 j).continuousAt.eventually_lt
        continuousAt_const (eK' j)
    · exact (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.2.2.1 j).continuousAt.eventually_lt
        continuousAt_const (ec j)
    · exact (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.2.2.2.2 q.1 q.2).continuousAt.eventually_lt
        continuousAt_const (eR q)
    · exact continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : Zp Sx J Hh => z.1.2.2.2.1 q.1 q.2).continuousAt (eπ q)
    · exact continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : Zp Sx J Hh => ∑ s, z.1.2.2.2.1 q.1 s * z.1.2.2.2.2 s q.2).continuousAt
        (er q)
    · exact continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : Zp Sx J Hh => z.2.1 h).continuousAt (ey h)
    · exact (by fun_prop : Continuous fun z : Zp Sx J Hh => z.2.1 h).continuousAt.eventually_lt
        continuousAt_const (ey' h)
    · exact continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : Zp Sx J Hh => z.2.2 h).continuousAt (eS h)
    · exact (by fun_prop : Continuous fun z : Zp Sx J Hh => z.2.2 h).continuousAt.eventually_lt
        continuousAt_const (eS' h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ev
  set Dc := {z : Zp Sx J Hh | (∀ h, ∑ s, z.1.2.2.2.1 h s = 1) ∧ ∀ s j, 0 ≤ z.1.2.2.2.2 s j}
  have hDc : IsClosed Dc := by
    simp only [Dc, Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun h => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun s => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
  set N := Metric.closedBall z0 (ε / 2) ∩ Dc
  have hNc : IsCompact N := (isCompact_closedBall z0 _).inter_right hDc
  have hNd : ∀ z ∈ N, Bd θl Kl Kh ch Rh rl yl yh Sl Sh z := by
    intro z hz
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
      hball (Metric.closedBall_subset_ball (half_lt_self hε) hz.1)
    exact ⟨fun j => (a1 j).le, fun j => ⟨(a2 j).le, (a3 j).le⟩, fun j => (a4 j).le,
      fun h s => hπl.trans (a6 (h, s)), hz.2.1, fun s j => ⟨hz.2.2 s j, (a5 (s, j)).le⟩,
      fun h j => (a7 (h, j)).le, fun h => ⟨(a8 h).le, (a9 h).le⟩, fun h => ⟨(a10 h).le, (a11 h).le⟩⟩
  have hyh : 0 < yh := hyl.trans (ey (Classical.arbitrary Hh)) |>.trans (ey' _)
  have hc := contOn_compact hNc hθl hKl hrl hyl hSl hRh hKh hyh hNd
  have hz0N : z0 ∈ N := ⟨Metric.mem_closedBall_self (by positivity), p4, p5⟩
  have hNn : N ∈ 𝓝[Dom] z0 :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z0 (half_pos hε)))
      (Filter.mem_of_superset self_mem_nhdsWithin fun z hz => ⟨hz.1.2.2.2.1, hz.1.2.2.2.2.1⟩)
  exact (hc z0 hz0N).mono_of_mem_nhdsWithin hNn

#print axioms ReducedJoint.ubox
#print axioms ReducedJoint.resvJ
#print axioms ReducedJoint.closedJ
#print axioms ReducedJoint.contOn_compact
#print axioms ReducedJoint.joint_cont

end ReducedJoint
