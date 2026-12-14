import ContinuousRevealed

/-! Stage 647 (draft): STRICTLY quasi-concave, strictly monotone, continuous utilities for Debreu consumers.

Stage 637 gave each Debreu consumer `x_k(p) = w(p)(e_k − p_k p)` a continuous, monotone, quasi-concave utility, but
with flat pieces (the ray through `x_k(p)` is indifferent), so choices were not unique. Gap D asked for STRICT
convexity. Here the flat pieces are bent away by a "flattening" function `h`.

Data: a compact price set `P` of unit prices with `p_k ≥ ε`, a weight `w` continuous on `P` with `ε ≤ w ≤ W`, and
`h : ℝ → ℝ` continuous, strictly convex, `h 0 = 0`, `h > 0` off `0`, with slope below one
(`h b − h a < b − a` for `a < b`), and COMPATIBLE with the trades:

  `∑_s q_s h(x_s(p) − x_s(q)) ≤ ε² (1 − q · p)`  for all `p, q ∈ P`.                      (★)

With `φ(t) = t − h(t)` (strictly concave, strictly increasing) and `ψ(t) = t/ε` for `t ≥ 0`, `t/W` for `t < 0`,

  `G(q, y) = −q_k + ψ( ∑_s q_s φ(y_s − x_s(q)) )`,   `U(y) = inf_{q ∈ P} G(q, y)`.

(i)   `U_trade`: `U(x(p)) = −p_k` (the `q`-term at `x(p)` is at least `−p_k`; this uses (★), `w ≥ ε`, `w ≤ W`).
(ii)  `rational_strict`: every OTHER bundle in the budget `p · y ≤ 0` is strictly worse: the choice is unique.
(iii) `strict_qc`: `U(t a + (1 − t) b) > min(U a, U b)` for `a ≠ b`, `0 < t < 1` (the infimum is attained on the
      compact `P`, and each `G(q, ·)` is strictly quasi-concave).
(iv)  `strict_mono`: more of some good and no less of any is strictly better.
(v)   `continuous`: `U` is continuous (infimum over a compact set of a jointly continuous function).

So Gap D is reduced to the existence of a compatible flattening `h`. The quadratic `h(t) = c t²` works only if
`w` is Lipschitz; for merely continuous `w`, `h` must be flatter than any quadratic near `0` at a rate set by the
modulus of continuity of `x`. That existence is stage 648.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace StrictRevealed
open ContinuousMantel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The kinked increasing transform. -/
def ψ (ε W t : ℝ) : ℝ := if 0 ≤ t then t / ε else t / W

/-- The strictly concave score of bundle `y` around anchor `a` at price `q`. -/
def I (h : ℝ → ℝ) (a q y : S → ℝ) : ℝ := ∑ s, q s * ((y s - a s) - h (y s - a s))

/-- The per-price utility. -/
def G (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) (q y : S → ℝ) : ℝ :=
  -q k + ψ ε W (I h (trade w k q) q y)

/-- The utility. -/
def U (P : Set (S → ℝ)) (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) (y : S → ℝ) : ℝ :=
  sInf ((fun q => G ε W h k w q y) '' P)

variable {ε W : ℝ}

lemma ψ_zero : ψ ε W 0 = 0 := by simp [ψ]

lemma ψ_lt (hε : 0 < ε) (hW : 0 < W) {a b : ℝ} (hab : a < b) : ψ ε W a < ψ ε W b := by
  unfold ψ
  split_ifs with ha hb hb
  · exact div_lt_div_of_pos_right hab hε
  · linarith
  · exact (div_neg_of_neg_of_pos (not_le.1 ha) hW).trans_le (div_nonneg hb hε.le)
  · exact div_lt_div_of_pos_right hab hW

lemma ψ_le (hε : 0 < ε) (hW : 0 < W) {a b : ℝ} (hab : a ≤ b) : ψ ε W a ≤ ψ ε W b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (ψ_lt hε hW h).le

lemma ψ_cont : Continuous (ψ ε W) := by
  unfold ψ
  refine continuous_if_le continuous_const continuous_id (continuous_id.div_const _).continuousOn
    (continuous_id.div_const _).continuousOn fun t ht => ?_
  rw [← ht]; simp

variable {h : ℝ → ℝ}

lemma phi_le (hsl : ∀ a b, a < b → h b - h a < b - a) {u v : ℝ} (huv : u ≤ v) :
    u - h u ≤ v - h v := by
  rcases eq_or_lt_of_le huv with e | l
  · rw [e]
  · linarith [hsl u v l]

omit [DecidableEq S] in
lemma I_eq (a q y : S → ℝ) : I h a q y = dot q y - dot q a - ∑ s, q s * h (y s - a s) := by
  unfold I dot
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

omit [DecidableEq S] in
/-- The score at the anchor is zero. -/
lemma I_self (h0 : h 0 = 0) (a q : S → ℝ) : I h a q a = 0 := by
  unfold I; simp [h0]

omit [DecidableEq S] in
/-- (ii) helper: off the anchor, inside the budget, the score is negative. -/
lemma I_neg (h0 : h 0 = 0) (hpos : ∀ t, t ≠ 0 → 0 < h t) {p a y : S → ℝ} (hp : ∀ s, 0 < p s) (ha : dot p a = 0)
    (hy : dot p y ≤ 0) (hne : y ≠ a) : I h a p y < 0 := by
  rw [I_eq, ha]
  obtain ⟨s0, hs0⟩ : ∃ s, y s ≠ a s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hh : ∀ s, 0 ≤ p s * h (y s - a s) := fun s => by
    by_cases e : y s - a s = 0
    · rw [e, h0, mul_zero]
    · exact mul_nonneg (hp s).le (hpos _ e).le
  have hlt : 0 < ∑ s, p s * h (y s - a s) :=
    lt_of_lt_of_le (mul_pos (hp s0) (hpos _ (sub_ne_zero.2 hs0)))
      (single_le_sum (f := fun s => p s * h (y s - a s)) (fun s _ => hh s) (mem_univ s0))
  linarith

/-- (i) helper: compatibility makes the `q`-term at `x(p)` at least `−p_k`. -/
lemma G_ge (hε : 0 < ε) (hW : 0 < W) {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hPε : ∀ p ∈ P, ∀ s, ε ≤ p s)
    {w : (S → ℝ) → ℝ} (hwε : ∀ p ∈ P, ε ≤ w p) (hwW : ∀ p ∈ P, w p ≤ W) (k : S)
    (hcomp : ∀ p ∈ P, ∀ q ∈ P, ∑ s, q s * h (trade w k p s - trade w k q s) ≤ ε ^ 2 * (1 - dot q p))
    {p q : S → ℝ} (hp : p ∈ P) (hq : q ∈ P) :
    -p k ≤ G ε W h k w q (trade w k p) := by
  unfold G
  have hI : w p * (q k - p k) ≤ I h (trade w k q) q (trade w k p) := by
    rw [I_eq, dot_trade, budget w k q (hP hq).1]
    have h1 := hcomp p hp q hq
    have h2 := dot_le_one q p (hP hq).1 (hP hp).1
    have h3 : ε ^ 2 ≤ w p * p k := by nlinarith [hwε p hp, hPε p hp k]
    nlinarith
  set D := q k - p k
  set J := I h (trade w k q) q (trade w k p)
  rcases le_or_gt 0 D with hD | hD
  · have hJ : ε * D ≤ J := le_trans (mul_le_mul_of_nonneg_right (hwε p hp) hD) hI
    have hJ0 : 0 ≤ J := le_trans (mul_nonneg hε.le hD) hJ
    have : D ≤ J / ε := by rw [le_div_iff₀ hε]; linarith
    unfold ψ; rw [ite_eq_left hJ0]
    linarith
  · rcases le_or_gt 0 J with hJ0 | hJ0
    · have : 0 ≤ ψ ε W J := by rw [← ψ_zero (ε := ε) (W := W)]; exact ψ_le hε hW hJ0
      linarith
    · have hJW : W * D ≤ J := le_trans (mul_le_mul_of_nonpos_right (hwW p hp) hD.le) hI
      have : D ≤ J / W := by rw [le_div_iff₀ hW]; linarith
      unfold ψ; rw [ite_eq_right (not_le.2 hJ0)]
      linarith

/-- Continuity of the per-price utility, jointly in the bundle and the (subtype) price. -/
lemma G_joint (_hε : 0 < ε) (_hW : 0 < W) {P : Set (S → ℝ)} {w : (S → ℝ) → ℝ} (hw : ContinuousOn w P)
    (hh : Continuous h) (k : S) :
    Continuous (fun r : (S → ℝ) × P => G ε W h k w r.2.1 r.1) := by
  have hq : Continuous fun r : (S → ℝ) × P => r.2.1 := continuous_subtype_val.comp continuous_snd
  have hwc : Continuous fun r : (S → ℝ) × P => w r.2.1 :=
    (hw.comp_continuous continuous_subtype_val Subtype.property).comp continuous_snd
  have hx : ∀ s, Continuous fun r : (S → ℝ) × P => trade w k r.2.1 s := fun s => by
    unfold trade dirk
    exact hwc.mul (continuous_const.sub (((continuous_apply k).comp hq).mul ((continuous_apply s).comp hq)))
  have hI : Continuous fun r : (S → ℝ) × P => I h (trade w k r.2.1) r.2.1 r.1 := by
    unfold I
    refine continuous_finsetSum _ fun s _ => ((continuous_apply s).comp hq).mul ?_
    have hd := ((continuous_apply s).comp continuous_fst).sub (hx s)
    exact hd.sub (hh.comp hd)
  unfold G
  exact ((continuous_apply k).comp hq).neg.add (ψ_cont.comp hI)

variable {P : Set (S → ℝ)} {w : (S → ℝ) → ℝ}

lemma G_contOn (hε : 0 < ε) (hW : 0 < W) (hw : ContinuousOn w P) (hh : Continuous h) (k : S) (y : S → ℝ) :
    ContinuousOn (fun q => G ε W h k w q y) P := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (G_joint hε hW hw hh k).comp (Continuous.prodMk continuous_const continuous_id)

lemma bdd (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hw : ContinuousOn w P) (hh : Continuous h)
    (k : S) (y : S → ℝ) : BddBelow ((fun q => G ε W h k w q y) '' P) :=
  (hPc.image_of_continuousOn (G_contOn hε hW hw hh k y)).bddBelow

lemma U_le (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hw : ContinuousOn w P) (hh : Continuous h)
    (k : S) {q : S → ℝ} (hq : q ∈ P) (y : S → ℝ) : U P ε W h k w y ≤ G ε W h k w q y :=
  csInf_le (bdd hε hW hPc hw hh k y) ⟨q, hq, rfl⟩

/-- The infimum is attained. -/
lemma attained (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hne : P.Nonempty)
    (hw : ContinuousOn w P) (hh : Continuous h) (k : S) (y : S → ℝ) :
    ∃ q ∈ P, U P ε W h k w y = G ε W h k w q y := by
  obtain ⟨q, hq, hmin⟩ := hPc.exists_isMinOn hne (G_contOn hε hW hw hh k y)
  refine ⟨q, hq, le_antisymm (U_le hε hW hPc hw hh k hq y) ?_⟩
  exact le_csInf (hne.image _) fun _ ⟨r, hr, e⟩ => e ▸ hmin hr

/-- Hypotheses on the flattening function and the data. -/
structure Flat (P : Set (S → ℝ)) (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) : Prop where
  hε : 0 < ε
  hW : 0 < W
  hP : P ⊆ Cap
  hPε : ∀ p ∈ P, ∀ s, ε ≤ p s
  hPc : IsCompact P
  hne : P.Nonempty
  hw : ContinuousOn w P
  hwε : ∀ p ∈ P, ε ≤ w p
  hwW : ∀ p ∈ P, w p ≤ W
  hh : Continuous h
  h0 : h 0 = 0
  hpos : ∀ t, t ≠ 0 → 0 < h t
  hsc : StrictConvexOn ℝ univ h
  hsl : ∀ a b, a < b → h b - h a < b - a
  hcomp : ∀ p ∈ P, ∀ q ∈ P, ∑ s, q s * h (trade w k p s - trade w k q s) ≤ ε ^ 2 * (1 - dot q p)

variable {k : S}

/-- (i) The chosen trade has utility exactly `−p_k`. -/
theorem U_trade (F : Flat P ε W h k w) {p : S → ℝ} (hp : p ∈ P) : U P ε W h k w (trade w k p) = -p k := by
  apply le_antisymm
  · refine (U_le F.hε F.hW F.hPc F.hw F.hh k hp _).trans_eq ?_
    unfold G; rw [I_self F.h0, ψ_zero, add_zero]
  · exact le_csInf (F.hne.image _) fun _ ⟨q, hq, e⟩ =>
      e ▸ G_ge F.hε F.hW F.hP F.hPε F.hwε F.hwW k F.hcomp hp hq

/-- (ii) Unique choice: every other affordable bundle is strictly worse. -/
theorem rational_strict (F : Flat P ε W h k w) {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ} (hy : dot p y ≤ 0)
    (hne : y ≠ trade w k p) : U P ε W h k w y < U P ε W h k w (trade w k p) := by
  rw [U_trade F hp]
  refine (U_le F.hε F.hW F.hPc F.hw F.hh k hp y).trans_lt ?_
  unfold G
  have hI := I_neg F.h0 F.hpos (F.hP hp).2 (budget w k p (F.hP hp).1) hy hne
  have : ψ ε W (I h (trade w k p) p y) < 0 := by
    rw [← ψ_zero (ε := ε) (W := W)]; exact ψ_lt F.hε F.hW hI
  linarith

/-- Strict concavity of the score in the bundle. -/
lemma I_strict (F : Flat P ε W h k w) {q a b : S → ℝ} (hq : ∀ s, 0 < q s) (c : S → ℝ) (hab : a ≠ b)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * I h c q a + (1 - t) * I h c q b < I h c q (t • a + (1 - t) • b) := by
  obtain ⟨s0, hs0⟩ : ∃ s, a s ≠ b s := by
    by_contra hc; push Not at hc; exact hab (funext hc)
  unfold I
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have e : ∀ s, (t • a + (1 - t) • b) s - c s = t * (a s - c s) + (1 - t) * (b s - c s) := fun s => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hle : ∀ s, h (t * (a s - c s) + (1 - t) * (b s - c s)) ≤ t * h (a s - c s) + (1 - t) * h (b s - c s) :=
    fun s => F.hsc.convexOn.2 (mem_univ _) (mem_univ _) ht0.le (by linarith) (by ring)
  refine sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
  · rw [e]; nlinarith [hle s, hq s]
  · rw [e]
    have hlt := F.hsc.2 (mem_univ (a s0 - c s0)) (mem_univ (b s0 - c s0)) (by intro h'; exact hs0 (by linarith))
      ht0 (by linarith : (0 : ℝ) < 1 - t) (by ring)
    simp only [smul_eq_mul] at hlt
    nlinarith [hq s0]

/-- (iii) Strict quasi-concavity. -/
theorem strict_qc (F : Flat P ε W h k w) {a b : S → ℝ} (hab : a ≠ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    min (U P ε W h k w a) (U P ε W h k w b) < U P ε W h k w (t • a + (1 - t) • b) := by
  obtain ⟨q, hq, hU⟩ := attained F.hε F.hW F.hPc F.hne F.hw F.hh k (t • a + (1 - t) • b)
  rw [hU]
  have hs := I_strict F (F.hP hq).2 (trade w k q) hab ht0 ht1
  set Ia := I h (trade w k q) q a
  set Ib := I h (trade w k q) q b
  unfold G
  rcases le_total Ia Ib with hle | hle
  · have : Ia < I h (trade w k q) q (t • a + (1 - t) • b) := by nlinarith
    have hψ := ψ_lt F.hε F.hW this
    have hUa := U_le F.hε F.hW F.hPc F.hw F.hh k hq a
    unfold G at hUa
    exact (min_le_left _ _).trans_lt (by linarith)
  · have : Ib < I h (trade w k q) q (t • a + (1 - t) • b) := by nlinarith
    have hψ := ψ_lt F.hε F.hW this
    have hUb := U_le F.hε F.hW F.hPc F.hw F.hh k hq b
    unfold G at hUb
    exact (min_le_right _ _).trans_lt (by linarith)

/-- (iv) Strict monotonicity. -/
theorem strict_mono (F : Flat P ε W h k w) {y y' : S → ℝ} (hle : ∀ s, y s ≤ y' s) (hne : y ≠ y') :
    U P ε W h k w y < U P ε W h k w y' := by
  obtain ⟨q, hq, hU⟩ := attained F.hε F.hW F.hPc F.hne F.hw F.hh k y'
  rw [hU]
  obtain ⟨s0, hs0⟩ : ∃ s, y s ≠ y' s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hI : I h (trade w k q) q y < I h (trade w k q) q y' := by
    unfold I
    refine sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
      (phi_le F.hsl (by linarith [hle s])) ((F.hP hq).2 s).le) ⟨s0, mem_univ _, ?_⟩
    have hlt : y s0 - trade w k q s0 < y' s0 - trade w k q s0 := by
      have := lt_of_le_of_ne (hle s0) hs0; linarith
    exact mul_lt_mul_of_pos_left (by linarith [F.hsl _ _ hlt]) ((F.hP hq).2 s0)
  refine (U_le F.hε F.hW F.hPc F.hw F.hh k hq y).trans_lt ?_
  unfold G
  linarith [ψ_lt F.hε F.hW hI]

/-- (v) Continuity. -/
theorem continuous (F : Flat P ε W h k w) : Continuous (U P ε W h k w) := by
  have hK : IsCompact (univ : Set P) := isCompact_iff_isCompact_univ.1 F.hPc
  have hc := hK.continuous_sInf (f := fun y (q : P) => G ε W h k w q.1 y)
    (G_joint F.hε F.hW F.hw F.hh k)
  refine hc.congr fun y => ?_
  unfold U
  congr 1
  ext v
  simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]

end StrictRevealed

end

#print axioms StrictRevealed.U_trade
#print axioms StrictRevealed.rational_strict
#print axioms StrictRevealed.strict_qc
#print axioms StrictRevealed.strict_mono
#print axioms StrictRevealed.continuous
