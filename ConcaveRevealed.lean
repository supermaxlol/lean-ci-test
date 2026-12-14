import ContinuousRevealed

/-! Stage 763 (draft): CONCAVE utilities for equilibrium data (Gap D, concave variant).

Stages 606, 637, 647 and 648 decompose any excess demand `z` on the `ε`-interior of the price cap
into Debreu trades `x_k(p) = w_k(p) (e_k − p_k p)` and rationalise each trade by a monotone,
(strictly) quasi-concave utility. This stage gives CONCAVE utilities, under one extra assumption:
each coordinate of `z` is Lipschitz on the `ε`-interior.

The utility is an Afriat-type lower envelope of affine functions over the whole (infinite) set of
observed prices, with closed-form Afriat numbers

  `U_p = −e^{K p_k}/K`,   `λ_p = e^{K p_k} / w(p)`.

The choice `λ ∝ 1/w` makes the multiplier form closed along the trade surface; the exponential
level makes it concave once `K` is large. The Afriat inequality `U_q ≤ U_p + λ_p p·(x_q − x_p)`
reduces to the scalar bound `core` with `a = p_k`, `b = q_k`, `c = p·q`, `r = w(q)/w(p)` and
`δ = |p − q|`; it holds for every pair of observed prices as soon as `8 (L_w/ε)² W ≤ K ε²`,
where `ε ≤ w ≤ W` and `L_w` is a Lipschitz constant of `w`.

(i)   `core`: the scalar inequality.
(ii)  `afriat`: the Afriat inequality for every pair of prices in `P`.
(iii) `U_trade`, `rational`: the chosen trade attains `U` and maximises it on the budget.
(iv)  `mono`, `concave`, `continuous`.
(v)   `decomposition`: Debreu decomposition on the `ε`-interior with continuous, monotone,
      CONCAVE utilities, for Lipschitz `z`.

Not covered: excess demand that is only continuous (not Lipschitz) on the interior.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace ConcaveRevealed
open ContinuousMantel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `exp x ≥ (1 + x/2)²` for `x ≥ −2`. -/
lemma sq_le_exp {x : ℝ} (hx : -2 ≤ x) : (1 + x / 2) ^ 2 ≤ Real.exp x := by
  have h1 := Real.add_one_le_exp (x / 2)
  have h2 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [h2]
  have h3 : 0 ≤ 1 + x / 2 := by linarith
  nlinarith

set_option maxHeartbeats 2000000 in
/-- (i) The scalar inequality behind every Afriat inequality. -/
lemma core {K ε W A a b c r δ : ℝ} (hK : 0 < K) (hε : 0 < ε) (hW : ε ≤ W) (_hA : 0 ≤ A)
    (hKA : 8 * A ^ 2 * W ≤ K * ε ^ 2) (hb : ε ≤ b) (hδ : 0 ≤ δ) (hδc : δ ^ 2 = 2 * (1 - c))
    (hrW : ε ≤ r * W) (hr1 : |r - 1| ≤ A * δ) :
    1 - K * (r * (a - b * c)) ≤ Real.exp (K * (b - a)) := by
  have hW0 : 0 < W := hε.trans_le hW
  have hr0 : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have hb0 : 0 < b := hε.trans_le hb
  have hKe : 8 * A ^ 2 ≤ K * ε := by
    have : 8 * A ^ 2 * ε ≤ 8 * A ^ 2 * W := mul_le_mul_of_nonneg_left hW (by positivity)
    have h2 : 8 * A ^ 2 * ε ≤ K * ε * ε := by nlinarith
    exact le_of_mul_le_mul_right h2 hε
  have hR : r * (a - b * c) = r * (a - b) + r * b * (δ ^ 2 / 2) := by rw [hδc]; ring
  have hX : 0 ≤ r * b * (δ ^ 2 / 2) := by positivity
  rw [hR]
  rcases lt_or_ge a b with hab | hab
  · -- `a < b`
    have hu0 : 0 < b - a := by linarith
    have he := sq_le_exp (x := K * (b - a)) (by nlinarith)
    have key : (r - 1) * (b - a) ≤ K * (b - a) ^ 2 / 4 + r * b * (δ ^ 2 / 2) := by
      rcases le_or_gt r 1 with h | h
      · have : (r - 1) * (b - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
        have : 0 ≤ K * (b - a) ^ 2 / 4 := by positivity
        linarith
      · have h1 : r - 1 ≤ A * δ := (le_abs_self _).trans hr1
        have h2 : (r - 1) * (b - a) ≤ A * δ * (b - a) := mul_le_mul_of_nonneg_right h1 hu0.le
        have h3 : ε * (δ ^ 2 / 2) ≤ r * b * (δ ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        have h4 : A * δ * (b - a) ≤ K * (b - a) ^ 2 / 4 + ε * (δ ^ 2 / 2) := by
          have hq : 0 ≤ K * ε / 2 - A ^ 2 := by nlinarith
          have : 0 ≤ (K * (b - a) / 2 - A * δ) ^ 2 + δ ^ 2 * (K * ε / 2 - A ^ 2) :=
            add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hq)
          have : K * (A * δ * (b - a)) ≤ K * (K * (b - a) ^ 2 / 4 + ε * (δ ^ 2 / 2)) := by
            nlinarith
          exact le_of_mul_le_mul_left this hK
        linarith
    have := mul_le_mul_of_nonneg_left key hK.le
    nlinarith
  · -- `a ≥ b`
    have hd : 0 ≤ a - b := by linarith
    rcases le_or_gt 1 r with h1 | h1
    · have he := Real.add_one_le_exp (K * (b - a))
      have : a - b ≤ r * (a - b) := by nlinarith
      have : K * (a - b) ≤ K * (r * (a - b) + r * b * (δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK.le
      nlinarith
    · rcases le_or_gt (A * δ) (1 / 2) with h2 | h2
      · have hr2 : 1 / 2 ≤ r := by
          have := (neg_le_abs (r - 1)).trans hr1
          linarith
        rcases le_or_gt 2 (K * (a - b)) with h3 | h3
        · have : (a - b) / 2 ≤ r * (a - b) := by nlinarith
          have : 1 ≤ K * (r * (a - b) + r * b * (δ ^ 2 / 2)) := by
            have : K * ((a - b) / 2) ≤ K * (r * (a - b) + r * b * (δ ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hK.le
            nlinarith
          have := Real.exp_pos (K * (b - a))
          linarith
        · have he := sq_le_exp (x := K * (b - a)) (by nlinarith)
          have h4 : (1 - r) * (a - b) ≤ A * δ * (a - b) := by
            have := (neg_le_abs (r - 1)).trans hr1
            exact mul_le_mul_of_nonneg_right (by linarith) hd
          have h5 : ε * (δ ^ 2 / 4) ≤ r * b * (δ ^ 2 / 2) := by
            have : ε / 2 ≤ r * b := by nlinarith
            nlinarith [sq_nonneg δ]
          have h6 : A * δ * (a - b) ≤ K * (a - b) ^ 2 / 4 + ε * (δ ^ 2 / 4) := by
            have hq : 0 ≤ K * ε / 4 - A ^ 2 := by nlinarith
            have : 0 ≤ (K * (a - b) / 2 - A * δ) ^ 2 + δ ^ 2 * (K * ε / 4 - A ^ 2) :=
              add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hq)
            have : K * (A * δ * (a - b)) ≤ K * (K * (a - b) ^ 2 / 4 + ε * (δ ^ 2 / 4)) := by
              nlinarith
            exact le_of_mul_le_mul_left this hK
          have key : (a - b) - (r * (a - b) + r * b * (δ ^ 2 / 2)) ≤ K * (a - b) ^ 2 / 4 := by
            nlinarith
          have := mul_le_mul_of_nonneg_left key hK.le
          nlinarith
      · have hA0 : 0 < A := by
          by_contra h
          push Not at h
          nlinarith
        have h4 : 1 < 4 * (A * δ) ^ 2 := by nlinarith
        have h5 : 2 * W < K * ε ^ 2 * δ ^ 2 := by
          have : 8 * A ^ 2 * W * δ ^ 2 ≤ K * ε ^ 2 * δ ^ 2 :=
            mul_le_mul_of_nonneg_right hKA (sq_nonneg δ)
          nlinarith
        have h6 : K * ε ^ 2 * δ ^ 2 ≤ K * (r * W) * b * δ ^ 2 := by
          have : ε * ε ≤ r * W * b := by nlinarith
          have : K * (ε * ε) * δ ^ 2 ≤ K * (r * W * b) * δ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
            exact mul_le_mul_of_nonneg_left this hK.le
          nlinarith
        have h7 : 1 < K * (r * b * (δ ^ 2 / 2)) := by
          have : W < K * (r * b * (δ ^ 2 / 2)) * W := by nlinarith
          by_contra h
          push Not at h
          nlinarith
        have : 0 ≤ K * (r * (a - b)) := by positivity
        have := Real.exp_pos (K * (b - a))
        nlinarith

/-- Squared distance. -/
def dist2 (p q : S → ℝ) : ℝ := ∑ s, (p s - q s) ^ 2

omit [DecidableEq S] in
lemma dist2_eq {p q : S → ℝ} (hp : p ∈ (Cap : Set (S → ℝ))) (hq : q ∈ (Cap : Set (S → ℝ))) :
    dist2 p q = 2 * (1 - dot p q) := by
  have : ∑ s, (p s - q s) ^ 2 = dot p p + dot q q - 2 * dot p q := by
    unfold dot
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  unfold dist2
  rw [this, hp.1, hq.1]
  ring

/-- (ii) The Afriat inequality for every pair of observed prices. -/
theorem afriat {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) {ε W L K : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 ≤ L) (hk : ∀ q ∈ P, ε ≤ q k) (hwε : ∀ q ∈ P, ε ≤ w q)
    (hwW : ∀ q ∈ P, w q ≤ W) (hLip : ∀ p ∈ P, ∀ q ∈ P, |w q - w p| ≤ L * √(dist2 p q))
    (hKA : 8 * (L / ε) ^ 2 * W ≤ K * ε ^ 2) {p q : S → ℝ} (hp : p ∈ P) (hq : q ∈ P) :
    Real.exp (K * p k) / K - Real.exp (K * p k) / w p * dot p (trade w k q) ≤
      Real.exp (K * q k) / K := by
  have hwp : 0 < w p := hε.trans_le (hwε p hp)
  have hW : ε ≤ W := (hwε p hp).trans (hwW p hp)
  set δ := √(dist2 p q) with hδ
  have hδc : δ ^ 2 = 2 * (1 - dot p q) := by
    rw [hδ, Real.sq_sqrt (show 0 ≤ dist2 p q from sum_nonneg fun s _ => sq_nonneg _), dist2_eq (hP hp) (hP hq)]
  have hrW : ε ≤ w q / w p * W := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hwp]
    have := hwW p hp
    have := hwε q hq
    nlinarith
  have hr1 : |w q / w p - 1| ≤ L / ε * δ := by
    rw [show w q / w p - 1 = (w q - w p) / w p by field_simp, abs_div, abs_of_pos hwp,
      div_le_iff₀ hwp]
    have h1 := hLip p hp q hq
    have h2 : L / ε * δ * ε ≤ L / ε * δ * w p :=
      mul_le_mul_of_nonneg_left (hwε p hp) (by positivity)
    have h3 : L / ε * δ * ε = L * δ := by field_simp
    linarith
  have hc := core (a := p k) hK hε hW (by positivity) hKA (hk q hq) (Real.sqrt_nonneg _) hδc hrW hr1
  rw [dot_trade]
  have e1 : Real.exp (K * p k) / w p * (w q * (p k - q k * dot p q)) =
      Real.exp (K * p k) * (w q / w p * (p k - q k * dot p q)) := by ring
  have e2 : Real.exp (K * q k) = Real.exp (K * p k) * Real.exp (K * (q k - p k)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have hpos : 0 ≤ Real.exp (K * p k) / K := by positivity
  have h := mul_le_mul_of_nonneg_left hc hpos
  have e3 : Real.exp (K * p k) / K * (1 - K * (w q / w p * (p k - q k * dot p q))) =
      Real.exp (K * p k) / K - Real.exp (K * p k) * (w q / w p * (p k - q k * dot p q)) := by
    field_simp
  have e4 : Real.exp (K * p k) / K * Real.exp (K * (q k - p k)) =
      Real.exp (K * p k) * Real.exp (K * (q k - p k)) / K := by ring
  linarith

/-- The affine pieces of the utility. -/
def G (K : ℝ) (w : (S → ℝ) → ℝ) (k : S) (y : S → ℝ) (p : S → ℝ) : ℝ :=
  Real.exp (K * p k) / K - Real.exp (K * p k) / w p * dot p y

/-- The concave utility: the lower envelope `−sup_p G(y, p)` over the observed prices. -/
def U (P : Set (S → ℝ)) (K : ℝ) (w : (S → ℝ) → ℝ) (k : S) (y : S → ℝ) : ℝ :=
  - sSup (G K w k y '' P)

omit [DecidableEq S] in
lemma neg_dot_le {p : S → ℝ} (hp : p ∈ (Cap : Set (S → ℝ))) (y : S → ℝ) :
    -dot p y ≤ ∑ s, |y s| := by
  unfold dot
  rw [← sum_neg_distrib]
  refine sum_le_sum fun s _ => ?_
  have h1 := RevealedUtility.coord_le_one hp s
  have h2 : -(p s * y s) ≤ |p s * y s| := neg_le_abs _
  rw [abs_mul, abs_of_pos (hp.2 s)] at h2
  nlinarith [abs_nonneg (y s)]

omit [DecidableEq S] in
lemma G_le {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (w : (S → ℝ) → ℝ) (k : S) (y : S → ℝ)
    {p : S → ℝ} (hp : p ∈ (Cap : Set (S → ℝ))) (hw : ε ≤ w p) :
    G K w k y p ≤ Real.exp K / K + Real.exp K / ε * ∑ s, |y s| := by
  have hwp : 0 < w p := hε.trans_le hw
  have he : Real.exp (K * p k) ≤ Real.exp K :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hK.le (RevealedUtility.coord_le_one hp k))
  have h1 : Real.exp (K * p k) / K ≤ Real.exp K / K := div_le_div_of_nonneg_right he hK.le
  have h2 : Real.exp (K * p k) / w p ≤ Real.exp K / ε := by
    rw [div_le_div_iff₀ hwp hε]
    have := Real.exp_pos (K * p k)
    nlinarith
  have hs : 0 ≤ ∑ s, |y s| := sum_nonneg fun s _ => abs_nonneg _
  have h3 : Real.exp (K * p k) / w p * (-dot p y) ≤ Real.exp (K * p k) / w p * ∑ s, |y s| :=
    mul_le_mul_of_nonneg_left (neg_dot_le hp y) (by positivity)
  have h4 : Real.exp (K * p k) / w p * ∑ s, |y s| ≤ Real.exp K / ε * ∑ s, |y s| :=
    mul_le_mul_of_nonneg_right h2 hs
  have e : Real.exp (K * p k) / w p * (-dot p y) = -(Real.exp (K * p k) / w p * dot p y) := by
    ring
  unfold G
  linarith

omit [DecidableEq S] in
lemma G_bdd {P : Set (S → ℝ)} (hP : P ⊆ Cap) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (w : (S → ℝ) → ℝ) (hw : ∀ q ∈ P, ε ≤ w q) (k : S) (y : S → ℝ) :
    BddAbove (G K w k y '' P) :=
  ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact G_le hK hε w k y (hP hp) (hw p hp)⟩

/-- (iii) The chosen trade attains utility `−e^{K q_k}/K`. -/
theorem U_trade {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) {ε W L K : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 ≤ L) (hk : ∀ q ∈ P, ε ≤ q k) (hwε : ∀ q ∈ P, ε ≤ w q)
    (hwW : ∀ q ∈ P, w q ≤ W) (hLip : ∀ p ∈ P, ∀ q ∈ P, |w q - w p| ≤ L * √(dist2 p q))
    (hKA : 8 * (L / ε) ^ 2 * W ≤ K * ε ^ 2) {q : S → ℝ} (hq : q ∈ P) :
    U P K w k (trade w k q) = -(Real.exp (K * q k) / K) := by
  unfold U
  congr 1
  apply le_antisymm
  · refine csSup_le ⟨_, q, hq, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact afriat hP w k hε hK hL hk hwε hwW hLip hKA hp hq
  · refine le_csSup (G_bdd hP hK hε w hwε k _) ⟨q, hq, ?_⟩
    unfold G
    rw [budget w k q (hP hq).1]
    ring

/-- (iii') At every observed price the trade maximises `U` on the budget. -/
theorem rational {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) {ε W L K : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 ≤ L) (hk : ∀ q ∈ P, ε ≤ q k) (hwε : ∀ q ∈ P, ε ≤ w q)
    (hwW : ∀ q ∈ P, w q ≤ W) (hLip : ∀ p ∈ P, ∀ q ∈ P, |w q - w p| ≤ L * √(dist2 p q))
    (hKA : 8 * (L / ε) ^ 2 * W ≤ K * ε ^ 2) {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ}
    (hy : dot p y ≤ 0) : U P K w k y ≤ U P K w k (trade w k p) := by
  rw [U_trade hP w k hε hK hL hk hwε hwW hLip hKA hp]
  unfold U
  rw [neg_le_neg_iff]
  refine le_csSup_of_le (G_bdd hP hK hε w hwε k y) ⟨p, hp, rfl⟩ ?_
  unfold G
  have hwp : 0 < w p := hε.trans_le (hwε p hp)
  have : Real.exp (K * p k) / w p * dot p y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
  linarith

omit [DecidableEq S] in
/-- (iv) Monotone. -/
theorem mono {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) (w : (S → ℝ) → ℝ) (k : S)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hwε : ∀ q ∈ P, ε ≤ w q) {y y' : S → ℝ}
    (h : ∀ s, y s ≤ y' s) : U P K w k y ≤ U P K w k y' := by
  unfold U
  rw [neg_le_neg_iff]
  obtain ⟨p0, hp0⟩ := hne
  refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_csSup_of_le (G_bdd hP hK hε w hwε k y) ⟨p, hp, rfl⟩ ?_
  have hwp : 0 < w p := hε.trans_le (hwε p hp)
  have hd : dot p y ≤ dot p y' :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) ((hP hp).2 s).le
  have : Real.exp (K * p k) / w p * dot p y ≤ Real.exp (K * p k) / w p * dot p y' :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  unfold G
  linarith

omit [DecidableEq S] in
lemma dot_comb (p y y' : S → ℝ) (a b : ℝ) :
    dot p (a • y + b • y') = a * dot p y + b * dot p y' := by
  unfold dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

omit [DecidableEq S] in
/-- (iv') Concave. -/
theorem concave {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) (w : (S → ℝ) → ℝ) (k : S)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hwε : ∀ q ∈ P, ε ≤ w q) :
    ConcaveOn ℝ Set.univ (U P K w k) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold U
  obtain ⟨p0, hp0⟩ := hne
  have hs : sSup (G K w k (a • y + b • y') '' P) ≤
      a * sSup (G K w k y '' P) + b * sSup (G K w k y' '' P) := by
    refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have e : G K w k (a • y + b • y') p = a * G K w k y p + b * G K w k y' p := by
      unfold G
      rw [dot_comb]
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have h1 : a * G K w k y p ≤ a * sSup (G K w k y '' P) :=
      mul_le_mul_of_nonneg_left (le_csSup (G_bdd hP hK hε w hwε k y) ⟨p, hp, rfl⟩) ha
    have h2 : b * G K w k y' p ≤ b * sSup (G K w k y' '' P) :=
      mul_le_mul_of_nonneg_left (le_csSup (G_bdd hP hK hε w hwε k y') ⟨p, hp, rfl⟩) hb
    rw [e]
    linarith
  linarith

omit [DecidableEq S] in
/-- (iv'') Continuous (a finite concave function on `ℝ^S`). -/
theorem continuous {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) (w : (S → ℝ) → ℝ)
    (k : S) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hwε : ∀ q ∈ P, ε ≤ w q) :
    Continuous (U P K w k) :=
  continuousOn_univ.1 ((concave hP hne w k hε hK hwε).continuousOn isOpen_univ)

/-- (v) Debreu decomposition on the `ε`-interior with continuous, monotone, CONCAVE utilities,
when every coordinate of `z` is `L`-Lipschitz on the interior. -/
theorem decomposition (z : (S → ℝ) → S → ℝ) (ε M L K : ℝ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hK : 0 < K)
    (hKA : 8 * ((M / ε + 1 + L) / ε) ^ 2 * (M / ε + 1 + M) ≤ K * ε ^ 2) :
    let P : Set (S → ℝ) := {p | p ∈ (Cap : Set (S → ℝ)) ∧ ∀ s, ε ≤ p s}
    P.Nonempty → (∀ p ∈ P, dot p (z p) = 0) → (∀ k, ∀ q ∈ P, |z q k| ≤ M) →
    (∀ k, ∀ p ∈ P, ∀ q ∈ P, |z q k - z p k| ≤ L * √(dist2 p q)) →
    let w : S → (S → ℝ) → ℝ := fun k q => (M / ε + 1) * q k + z q k
    let x : S → (S → ℝ) → S → ℝ := fun k => trade (w k) k
    (∀ p ∈ P, ∀ s, z p s = ∑ k, x k p s) ∧
    (∀ k, ∀ p ∈ P, dot p (x k p) = 0) ∧
    (∀ k, ∀ p ∈ P, ∀ y, dot p y ≤ 0 → U P K (w k) k y ≤ U P K (w k) k (x k p)) ∧
    (∀ k, Continuous (U P K (w k) k)) ∧
    (∀ k y y', (∀ s, y s ≤ y' s) → U P K (w k) k y ≤ U P K (w k) k y') ∧
    (∀ k, ConcaveOn ℝ Set.univ (U P K (w k) k)) := by
  intro P hne hW hz hzL w x
  have hP : P ⊆ Cap := fun p hp => hp.1
  have hwε : ∀ k, ∀ q ∈ P, ε ≤ w k q := fun k q hq =>
    ContinuousRevealed.weight_ge z k hε hM (hz k q hq) (hq.2 k)
  have hc0 : 0 ≤ M / ε + 1 := by positivity
  have hwW : ∀ k, ∀ q ∈ P, w k q ≤ M / ε + 1 + M := by
    intro k q hq
    have h1 : (M / ε + 1) * q k ≤ M / ε + 1 :=
      mul_le_of_le_one_right hc0 (RevealedUtility.coord_le_one hq.1 k)
    have h2 := le_abs_self (z q k)
    have h3 := hz k q hq
    show (M / ε + 1) * q k + z q k ≤ M / ε + 1 + M
    linarith
  have hLip : ∀ k, ∀ p ∈ P, ∀ q ∈ P, |w k q - w k p| ≤ (M / ε + 1 + L) * √(dist2 p q) := by
    intro k p hp q hq
    have hk : |q k - p k| ≤ √(dist2 p q) := by
      apply Real.abs_le_sqrt
      have := single_le_sum (f := fun s => (p s - q s) ^ 2) (fun s _ => sq_nonneg _)
        (mem_univ k)
      unfold dist2
      nlinarith [this]
    have e : w k q - w k p = (M / ε + 1) * (q k - p k) + (z q k - z p k) := by
      show (M / ε + 1) * q k + z q k - ((M / ε + 1) * p k + z p k) = _
      ring
    rw [e]
    calc |(M / ε + 1) * (q k - p k) + (z q k - z p k)|
        ≤ |(M / ε + 1) * (q k - p k)| + |z q k - z p k| := abs_add_le _ _
      _ = (M / ε + 1) * |q k - p k| + |z q k - z p k| := by rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ (M / ε + 1) * √(dist2 p q) + L * √(dist2 p q) := by
          have := hzL k p hp q hq
          nlinarith
      _ = (M / ε + 1 + L) * √(dist2 p q) := by ring
  have hLw : 0 ≤ M / ε + 1 + L := by positivity
  have hk : ∀ k, ∀ q ∈ P, ε ≤ q k := fun k q hq => hq.2 k
  refine ⟨fun p hp s => decomp (M / ε + 1) z p hp.1.1 (hW p hp) s,
    fun k p hp => budget _ k p hp.1.1,
    fun k p hp y hy => rational hP (w k) k hε hK hLw (hk k) (hwε k) (hwW k) (hLip k) hKA hp hy,
    fun k => continuous hP hne (w k) k hε hK (hwε k),
    fun k y y' h => mono hP hne (w k) k hε hK (hwε k) h,
    fun k => concave hP hne (w k) k hε hK (hwε k)⟩

end ConcaveRevealed

end

#print axioms ConcaveRevealed.core
#print axioms ConcaveRevealed.afriat
#print axioms ConcaveRevealed.U_trade
#print axioms ConcaveRevealed.rational
#print axioms ConcaveRevealed.mono
#print axioms ConcaveRevealed.concave
#print axioms ConcaveRevealed.continuous
#print axioms ConcaveRevealed.decomposition
