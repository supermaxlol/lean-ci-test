import RevealedUtility

/-! Stage 637 (draft): a CONTINUOUS (Lipschitz), monotone, quasi-concave utility for each Debreu consumer.

Stage 606 rationalised each trade `x_k(p) = w(p)(e_k − p_k p)` by `U_k(y) = −sup{p_k : p ∈ P, p · y ≤ 0}`, which is
monotone and quasi-concave but in general only semicontinuous (it jumps where `y` stops being affordable at any
price in `P`). Here the hard affordability cut-off is replaced by a linear penalty:

  `V_k(y) = − sup_{q ∈ P} [ q_k − L · max(q · y, 0) ]`,   `L = 1/ε`.

(i)   `key`: for unit `p, q` and a weight `w(p) ≥ ε`, `q_k − p_k ≤ L · max(q · x_k(p), 0)`.
      Indeed `q · x_k(p) = w(p)(q_k − p_k (q · p))` (stage 372 `dot_trade`) and `q · p ≤ 1`, so
      `q_k − p_k ≤ q · x_k(p) / w(p)`, and `w(p) ≥ ε`.
(ii)  `V_trade`: `V_k(x_k(p)) = −p_k`; `rational`: every `y` with `p · y ≤ 0` has `V_k(y) ≤ −p_k`.
(iii) `mono`: more of every good is at least as good.
(iv)  `quasiconcave`: the upper level sets are intersections of half-spaces (one per `q` with `q_k + r > 0`).
(v)   `lipschitz`: `|V_k(y) − V_k(y')| ≤ L · |S| · ‖y − y'‖_∞`, so `V_k` is continuous.
(vi)  `decomposition`: with `P` the prices with all coordinates `≥ ε`, every Walras `z` bounded by `M` on `P`
      is the sum of `n` budget-exhausting trades, each the choice of a consumer with a continuous, monotone,
      quasi-concave utility. No continuity or Lipschitz bound on `z` is needed.

The only property of the 606 weights used is the uniform lower bound `w ≥ ε`
(`(M/ε + 1) q_k + z_k(q) ≥ M + ε − M`). This is the uniform bound that finding 76 asked for, obtained
here from the explicit Debreu weights instead of Afriat multipliers.

Still OPEN (Gap D): strict convexity. `V_k` has flat pieces: along the ray `s · x_k(p)`, `s ≥ ε / w(p)`,
every point is also optimal. Concavity (as opposed to quasi-concavity) is also not claimed.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace ContinuousRevealed
open ContinuousMantel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The penalised score of bundle `y` at price `q`. -/
def F (L : ℝ) (k : S) (y : S → ℝ) (q : S → ℝ) : ℝ := q k - L * max (dot q y) 0

/-- The continuous revealed utility. -/
def V (P : Set (S → ℝ)) (L : ℝ) (k : S) (y : S → ℝ) : ℝ := - sSup (F L k y '' P)

omit [DecidableEq S] in
lemma F_bdd {P : Set (S → ℝ)} (hP : P ⊆ Cap) {L : ℝ} (hL : 0 ≤ L) (k : S) (y : S → ℝ) :
    BddAbove (F L k y '' P) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 := RevealedUtility.coord_le_one (hP hq) k
  have h2 : 0 ≤ L * max (dot q y) 0 := mul_nonneg hL (le_max_right _ _)
  unfold F
  linarith

omit [DecidableEq S] in
/-- `r ≤ V y` iff every score is at most `−r`. -/
lemma le_V_iff {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 ≤ L) (k : S)
    (y : S → ℝ) (r : ℝ) : r ≤ V P L k y ↔ ∀ q ∈ P, F L k y q ≤ -r := by
  unfold V
  rw [le_neg, csSup_le_iff (F_bdd hP hL k y) (hne.image _)]
  constructor
  · intro h q hq
    have := h _ ⟨q, hq, rfl⟩
    linarith
  · rintro h _ ⟨q, hq, rfl⟩
    linarith [h q hq]

omit [DecidableEq S] in
/-- Any price in `P` caps the utility. -/
lemma V_le {P : Set (S → ℝ)} (hP : P ⊆ Cap) {L : ℝ} (hL : 0 ≤ L) (k : S) {q : S → ℝ} (hq : q ∈ P)
    (y : S → ℝ) : V P L k y ≤ - F L k y q := by
  unfold V
  rw [neg_le_neg_iff]
  exact le_csSup (F_bdd hP hL k y) ⟨q, hq, rfl⟩

omit [DecidableEq S] in
/-- Unit vectors: `q · p ≤ 1`. -/
lemma dot_le_one {p q : S → ℝ} (hp : p ∈ (Cap : Set (S → ℝ))) (hq : q ∈ (Cap : Set (S → ℝ))) :
    dot q p ≤ 1 := by
  have h : 0 ≤ ∑ s, (q s - p s) ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have e : ∑ s, (q s - p s) ^ 2 = dot q q + dot p p - 2 * dot q p := by
    unfold dot
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [e, hq.1, hp.1] at h
  linarith

/-- (i) The key inequality. -/
lemma key (w : (S → ℝ) → ℝ) (k : S) {ε : ℝ} (hε : 0 < ε) {p q : S → ℝ}
    (hp : p ∈ (Cap : Set (S → ℝ))) (hq : q ∈ (Cap : Set (S → ℝ))) (hw : ε ≤ w p) :
    q k - p k ≤ (1 / ε) * max (dot q (trade w k p)) 0 := by
  have hwp : 0 < w p := hε.trans_le hw
  have hd := dot_trade w k p q
  have hqp := dot_le_one hp hq
  have hpk : 0 < p k := hp.2 k
  -- `q_k − p_k ≤ (q · x) / w`
  have h1 : q k - p k ≤ dot q (trade w k p) / w p := by
    rw [hd, mul_div_cancel_left₀ _ hwp.ne']
    nlinarith
  rcases le_or_gt (dot q (trade w k p)) 0 with h | h
  · have : dot q (trade w k p) / w p ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hwp.le
    have : 0 ≤ (1 / ε) * max (dot q (trade w k p)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  · rw [max_eq_left h.le]
    have h2 : dot q (trade w k p) / w p ≤ dot q (trade w k p) / ε :=
      div_le_div_of_nonneg_left h.le hε hw
    rw [one_div_mul_eq_div]
    linarith

/-- (ii) The chosen trade has utility exactly `−p_k`. -/
theorem V_trade {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ q ∈ P, ε ≤ w q) {p : S → ℝ} (hp : p ∈ P) :
    V P (1 / ε) k (trade w k p) = -p k := by
  have hL : (0 : ℝ) ≤ 1 / ε := by positivity
  apply le_antisymm
  · have h := V_le hP hL k hp (trade w k p)
    have hb : dot p (trade w k p) = 0 := budget w k p (hP hp).1
    unfold F at h
    rw [hb, max_self, mul_zero, sub_zero] at h
    exact h
  · rw [le_V_iff hP ⟨p, hp⟩ hL]
    intro q hq
    unfold F
    have := key w k hε (hP hp) (hP hq) (hw p hp)
    linarith

/-- (ii') At every price in `P`, the trade maximises `V` on the budget. -/
theorem rational {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ q ∈ P, ε ≤ w q) {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ} (hy : dot p y ≤ 0) :
    V P (1 / ε) k y ≤ V P (1 / ε) k (trade w k p) := by
  rw [V_trade hP w k hε hw hp]
  have h := V_le hP (by positivity : (0 : ℝ) ≤ 1 / ε) k hp y
  unfold F at h
  rw [max_eq_right hy, mul_zero, sub_zero] at h
  exact h

omit [DecidableEq S] in
/-- (iii) Monotone. -/
theorem mono {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 ≤ L) (k : S)
    {y y' : S → ℝ} (h : ∀ s, y s ≤ y' s) : V P L k y ≤ V P L k y' := by
  rw [le_V_iff hP hne hL]
  intro q hq
  have h0 := (le_V_iff hP hne hL k y (V P L k y)).1 le_rfl q hq
  have hd : dot q y ≤ dot q y' :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) ((hP hq).2 s).le
  have : L * max (dot q y) 0 ≤ L * max (dot q y') 0 :=
    mul_le_mul_of_nonneg_left (max_le_max hd le_rfl) hL
  unfold F at h0 ⊢
  linarith

omit [DecidableEq S] in
/-- (iv) Quasi-concave. -/
theorem quasiconcave {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 < L)
    (k : S) : QuasiconcaveOn ℝ Set.univ (V P L k) := by
  intro r y hy y' hy' a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and] at hy hy' ⊢
  rw [le_V_iff hP hne hL.le] at hy hy' ⊢
  intro q hq
  have h1 := hy q hq
  have h2 := hy' q hq
  unfold F at h1 h2 ⊢
  have hlin : dot q (a • y + b • y') = a * dot q y + b * dot q y' := by
    unfold dot
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun s _ => by ring
  rw [hlin]
  rcases le_or_gt (q k + r) 0 with hc | hc
  · have : 0 ≤ L * max (a * dot q y + b * dot q y') 0 := mul_nonneg hL.le (le_max_right _ _)
    linarith
  · -- both scores force `q · y, q · y' ≥ (q_k + r)/L > 0`
    have g1 : q k + r ≤ L * dot q y := by
      by_contra hn; push Not at hn
      have : L * max (dot q y) 0 < q k + r := by
        rcases le_or_gt (dot q y) 0 with hd | hd
        · rw [max_eq_right hd, mul_zero]; exact hc
        · rw [max_eq_left hd.le]; exact hn
      linarith
    have g2 : q k + r ≤ L * dot q y' := by
      by_contra hn; push Not at hn
      have : L * max (dot q y') 0 < q k + r := by
        rcases le_or_gt (dot q y') 0 with hd | hd
        · rw [max_eq_right hd, mul_zero]; exact hc
        · rw [max_eq_left hd.le]; exact hn
      linarith
    have g3 : q k + r ≤ L * (a * dot q y + b * dot q y') := by
      have e : L * (a * dot q y + b * dot q y') = a * (L * dot q y) + b * (L * dot q y') := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left g1 ha, mul_le_mul_of_nonneg_left g2 hb]
    have : L * (a * dot q y + b * dot q y') ≤ L * max (a * dot q y + b * dot q y') 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le
    linarith

omit [DecidableEq S] in
/-- `|q · y − q · y'| ≤ |S| ‖y − y'‖` for `q` in the unit cap. -/
lemma dot_lip {q : S → ℝ} (hq : q ∈ (Cap : Set (S → ℝ))) (y y' : S → ℝ) :
    |dot q y - dot q y'| ≤ Fintype.card S * dist y y' := by
  have e : dot q y - dot q y' = ∑ s, q s * (y s - y' s) := by
    unfold dot; rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [e]
  calc |∑ s, q s * (y s - y' s)| ≤ ∑ s, |q s * (y s - y' s)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, dist y y' := by
        refine sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_pos (hq.2 s)]
        have h1 := RevealedUtility.coord_le_one hq s
        have h2 : |y s - y' s| ≤ dist y y' := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist y y' s
        nlinarith [abs_nonneg (y s - y' s), (hq.2 s).le]
    _ = Fintype.card S * dist y y' := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq S] in
/-- One-sided Lipschitz bound. -/
lemma V_lip1 {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 ≤ L) (k : S)
    (y y' : S → ℝ) : V P L k y' - L * Fintype.card S * dist y y' ≤ V P L k y := by
  rw [le_V_iff hP hne hL]
  intro q hq
  have h0 := (le_V_iff hP hne hL k y' (V P L k y')).1 le_rfl q hq
  have hd := dot_lip (hP hq) y y'
  have hm : |max (dot q y) 0 - max (dot q y') 0| ≤ |dot q y - dot q y'| :=
    abs_max_sub_max_le_abs _ _ _
  have hm2 : max (dot q y') 0 - max (dot q y) 0 ≤ Fintype.card S * dist y y' := by
    have := (abs_le.1 (hm.trans hd)).1
    linarith
  have : L * (max (dot q y') 0 - max (dot q y) 0) ≤ L * (Fintype.card S * dist y y') :=
    mul_le_mul_of_nonneg_left hm2 hL
  unfold F at h0 ⊢
  nlinarith

omit [DecidableEq S] in
/-- (v) Lipschitz, hence continuous. -/
theorem lipschitz {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 ≤ L) (k : S)
    (y y' : S → ℝ) : dist (V P L k y) (V P L k y') ≤ L * Fintype.card S * dist y y' := by
  rw [Real.dist_eq, abs_le]
  have h1 := V_lip1 hP hne hL k y y'
  have h2 := V_lip1 hP hne hL k y' y
  rw [dist_comm y' y] at h2
  constructor <;> linarith

omit [DecidableEq S] in
theorem continuous {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hne : P.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (k : S) : Continuous (V P L k) := by
  have hc : (0 : ℝ) ≤ L * Fintype.card S := mul_nonneg hL (Nat.cast_nonneg _)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L * Fintype.card S, hc⟩)
    fun y y' => lipschitz hP hne hL k y y').continuous

omit [Fintype S] [DecidableEq S] in
/-- The 606 weights are at least `ε`. -/
lemma weight_ge (z : (S → ℝ) → S → ℝ) (k : S) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) {q : S → ℝ}
    (hz : |z q k| ≤ M) (hq : ε ≤ q k) : ε ≤ (M / ε + 1) * q k + z q k := by
  have h3 : M ≤ M / ε * q k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith
  have h4 := neg_abs_le (z q k)
  nlinarith

/-- (vi) Debreu decomposition on the `ε`-interior with CONTINUOUS, monotone, quasi-concave utilities. -/
theorem decomposition (z : (S → ℝ) → S → ℝ) (ε M : ℝ) (hε : 0 < ε) (hM : 0 ≤ M) :
    let P : Set (S → ℝ) := {p | p ∈ (Cap : Set (S → ℝ)) ∧ ∀ s, ε ≤ p s}
    P.Nonempty → (∀ p ∈ P, dot p (z p) = 0) → (∀ k, ∀ q ∈ P, |z q k| ≤ M) →
    let x : S → (S → ℝ) → S → ℝ := fun k => trade (fun q => (M / ε + 1) * q k + z q k) k
    (∀ p ∈ P, ∀ s, z p s = ∑ k, x k p s) ∧
    (∀ k, ∀ p ∈ P, dot p (x k p) = 0) ∧
    (∀ k, ∀ p ∈ P, ∀ y, dot p y ≤ 0 → V P (1 / ε) k y ≤ V P (1 / ε) k (x k p)) ∧
    (∀ k, Continuous (V P (1 / ε) k)) ∧
    (∀ k y y', (∀ s, y s ≤ y' s) → V P (1 / ε) k y ≤ V P (1 / ε) k y') ∧
    (∀ k, QuasiconcaveOn ℝ Set.univ (V P (1 / ε) k)) := by
  intro P hne hW hz x
  have hP : P ⊆ Cap := fun p hp => hp.1
  have hL : (0 : ℝ) < 1 / ε := by positivity
  have hw : ∀ k, ∀ q ∈ P, ε ≤ (M / ε + 1) * q k + z q k := fun k q hq =>
    weight_ge z k hε hM (hz k q hq) (hq.2 k)
  refine ⟨fun p hp s => ?_, fun k p hp => budget _ k p hp.1.1,
    fun k p hp y hy => rational hP _ k hε (hw k) hp hy, fun k => continuous hP hne hL.le k,
    fun k y y' h => mono hP hne hL.le k h, fun k => quasiconcave hP hne hL k⟩
  exact decomp (M / ε + 1) z p hp.1.1 (hW p hp) s

end ContinuousRevealed

end

#print axioms ContinuousRevealed.V_trade
#print axioms ContinuousRevealed.continuous
#print axioms ContinuousRevealed.quasiconcave
#print axioms ContinuousRevealed.decomposition
