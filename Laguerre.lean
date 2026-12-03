import Mathlib

/-!
# Stage 397a (draft): Laguerre's rule of signs for real exponential sums

`Ex m β l τ = Σ_{j<m} β_j exp(l_j τ)` with strictly increasing exponents `l`.

* `laguerre`: if `Ex m β l` alternates in sign `n + 1` times on the real line, the coefficient
  sequence `β_0, …, β_{m-1}` alternates in sign at least `n + 1` times.
* `eventually_sign`: `Ex m β l τ` has the sign of the last nonzero coefficient for large `τ`.

Proof of `laguerre`: induction; multiply by `exp(-c τ)` with `c` between the first two sign
blocks of `β`, then apply the mean value theorem (Rolle). This removes exactly one sign
change of the coefficients. This is the classical argument (Laguerre 1883), written for
alternation witnesses instead of root counts.
-/

open Finset Real Filter Topology

namespace Laguerre

/-- Finite exponential sum. -/
noncomputable def Ex (m : ℕ) (β l : ℕ → ℝ) (τ : ℝ) : ℝ := ∑ j ∈ range m, β j * exp (l j * τ)

/-- `f` alternates `n` times. -/
def AltF (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i < n, p i < p (i + 1)) ∧ ∀ i < n, f (p i) * f (p (i + 1)) < 0

/-- The sequence `β` (entries below `m`) alternates `n` times. -/
def AltS (β : ℕ → ℝ) (m n : ℕ) : Prop :=
  ∃ k : ℕ → ℕ, (∀ i < n, k i < k (i + 1)) ∧ k n < m ∧ ∀ i < n, β (k i) * β (k (i + 1)) < 0

theorem hasDerivAt_Ex (m : ℕ) (β l : ℕ → ℝ) (τ : ℝ) :
    HasDerivAt (Ex m β l) (Ex m (fun j => β j * l j) l τ) τ := by
  have h : ∀ j ∈ range m, HasDerivAt (fun τ => β j * exp (l j * τ))
      (β j * l j * exp (l j * τ)) τ := by
    intro j _
    have h := (((hasDerivAt_id' τ).const_mul (l j)).exp).const_mul (β j)
    convert h using 1
    ring
  show HasDerivAt (fun τ => ∑ j ∈ range m, β j * exp (l j * τ))
    (∑ j ∈ range m, β j * l j * exp (l j * τ)) τ
  convert HasDerivAt.sum h using 1
  ext x
  simp [Finset.sum_apply]

theorem Ex_shift (m : ℕ) (β l : ℕ → ℝ) (c τ : ℝ) :
    Ex m β (fun j => l j - c) τ = exp (-(c * τ)) * Ex m β l τ := by
  unfold Ex
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show (l j - c) * τ = -(c * τ) + l j * τ by ring, Real.exp_add]
  ring

theorem exists_pos_coef {m : ℕ} {β l : ℕ → ℝ} {τ : ℝ} (h : 0 < Ex m β l τ) :
    ∃ j < m, 0 < β j := by
  by_contra hc
  push Not at hc
  have : Ex m β l τ ≤ 0 := sum_nonpos fun j hj =>
    mul_nonpos_of_nonpos_of_nonneg (hc j (mem_range.mp hj)) (exp_pos _).le
  linarith

theorem exists_neg_coef {m : ℕ} {β l : ℕ → ℝ} {τ : ℝ} (h : Ex m β l τ < 0) :
    ∃ j < m, β j < 0 := by
  by_contra hc
  push Not at hc
  have : 0 ≤ Ex m β l τ := sum_nonneg fun j hj =>
    mul_nonneg (hc j (mem_range.mp hj)) (exp_pos _).le
  linarith

/-- Both signs among the coefficients. -/
theorem both_signs {m : ℕ} {β l : ℕ → ℝ} {n : ℕ} (h : AltF (Ex m β l) (n + 1)) :
    (∃ j < m, 0 < β j) ∧ ∃ j < m, β j < 0 := by
  obtain ⟨p, _, halt⟩ := h
  rcases mul_neg_iff.mp (halt 0 (by omega)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨exists_pos_coef h1, exists_neg_coef h2⟩
  · exact ⟨exists_pos_coef h2, exists_neg_coef h1⟩

/-- The first two sign blocks of a sequence with both signs. -/
theorem blocks {m : ℕ} {β : ℕ → ℝ} (h : (∃ j < m, 0 < β j) ∧ ∃ j < m, β j < 0) :
    ∃ ja jb, ja < jb ∧ jb < m ∧ β ja ≠ 0 ∧ β jb * β ja < 0 ∧ ∀ j < jb, 0 ≤ β j * β ja := by
  obtain ⟨⟨j1, hj1m, hj1⟩, ⟨j2, hj2m, hj2⟩⟩ := h
  have hP : ∃ j, j < m ∧ β j ≠ 0 := ⟨j1, hj1m, hj1.ne'⟩
  classical
  set ja := Nat.find hP with hja
  have hjaP := Nat.find_spec hP
  rw [← hja] at hjaP
  have hQ : ∃ j, j < m ∧ β j * β ja < 0 := by
    rcases lt_or_gt_of_ne hjaP.2 with hn | hp
    · exact ⟨j1, hj1m, mul_neg_of_pos_of_neg hj1 hn⟩
    · exact ⟨j2, hj2m, mul_neg_of_neg_of_pos hj2 hp⟩
  set jb := Nat.find hQ with hjb
  have hjbQ := Nat.find_spec hQ
  rw [← hjb] at hjbQ
  have hbefore : ∀ j < jb, 0 ≤ β j * β ja := by
    intro j hj
    have := Nat.find_min hQ (show j < Nat.find hQ by rw [← hjb]; exact hj)
    push Not at this
    exact this (by omega)
  have hne : jb ≠ ja := by
    intro e
    have := hjbQ.2
    rw [e] at this
    nlinarith [mul_self_nonneg (β ja)]
  have hnlt : ¬ jb < ja := by
    intro hlt
    have := Nat.find_min hP (show jb < Nat.find hP by rw [← hja]; exact hlt)
    apply this
    refine ⟨hjbQ.1, fun h0 => ?_⟩
    have := hjbQ.2
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  exact ⟨ja, jb, by omega, hjbQ.1, hjaP.2, hjbQ.2, hbefore⟩

/-- Rolle / mean value step: one alternation is lost under differentiation. -/
theorem alt_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (n : ℕ)
    (h : AltF f (n + 1)) : AltF f' n := by
  obtain ⟨p, hp, halt⟩ := h
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hmv : ∀ i, i < n + 1 → ∃ ξ, p i < ξ ∧ ξ < p (i + 1) ∧
      f' ξ * (p (i + 1) - p i) = f (p (i + 1)) - f (p i) := by
    intro i hi
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f f' (hp i hi) hc.continuousOn
      (fun x _ => hd x)
    refine ⟨ξ, hξ.1, hξ.2, ?_⟩
    have : p (i + 1) - p i ≠ 0 := (sub_pos.mpr (hp i hi)).ne'
    rw [he]
    field_simp
  choose! ξ hξ using hmv
  refine ⟨ξ, fun i hi => ?_, fun i hi => ?_⟩
  · have a := hξ i (by omega)
    have b := hξ (i + 1) (by omega)
    linarith [a.2.1, b.1]
  · obtain ⟨a1, a2, a3⟩ := hξ i (by omega)
    obtain ⟨b1, b2, b3⟩ := hξ (i + 1) (by omega)
    set A := f (p i)
    set B := f (p (i + 1))
    set C := f (p (i + 1 + 1))
    have hAB : A * B < 0 := halt i (by omega)
    have hBC : B * C < 0 := halt (i + 1) (by omega)
    have h1 : 0 < B * (B - A) := by nlinarith [mul_self_nonneg B]
    have h2 : B * (C - B) < 0 := by nlinarith [mul_self_nonneg B]
    have h3 : (B - A) * (C - B) < 0 := by
      by_contra hh
      push Not at hh
      nlinarith [mul_neg_of_pos_of_neg h1 h2, mul_nonneg hh (sq_nonneg B)]
    have d1 : 0 < p (i + 1) - p i := by linarith
    have d2 : 0 < p (i + 1 + 1) - p (i + 1) := by linarith
    have h4 : f' (ξ i) * f' (ξ (i + 1)) * ((p (i + 1) - p i) * (p (i + 1 + 1) - p (i + 1))) < 0 := by
      have : f' (ξ i) * f' (ξ (i + 1)) * ((p (i + 1) - p i) * (p (i + 1 + 1) - p (i + 1)))
          = (f' (ξ i) * (p (i + 1) - p i)) * (f' (ξ (i + 1)) * (p (i + 1 + 1) - p (i + 1))) := by
        ring
      rw [this, a3, b3]
      exact h3
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hh (mul_pos d1 d2).le]

/-- Lifting an alternation of the new coefficients `β_j (l_j - c)` back to `β`, with one more
alternation. -/
theorem lift {m n ja jb : ℕ} {β l : ℕ → ℝ} {c : ℝ} (hab : ja < jb) (hbm : jb < m)
    (hσ : β ja ≠ 0) (hjb : β jb * β ja < 0) (hbefore : ∀ j < jb, 0 ≤ β j * β ja)
    (hneg : ∀ j < jb, l j - c < 0) (hpos : ∀ j, jb ≤ j → j < m → 0 < l j - c)
    (h : AltS (fun j => β j * (l j - c)) m (n + 1)) : AltS β m (n + 2) := by
  obtain ⟨k, hk, hkm, halt⟩ := h
  set σ := β ja
  have hmono : ∀ i j, i ≤ j → j ≤ n + 1 → k i ≤ k j := by
    intro i j hij hj
    induction j with
    | zero => have : i = 0 := by omega
              rw [this]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with e | lt
      · rw [e]
      · have := hk j (by omega)
        have := ih (by omega) (by omega)
        omega
  have hkm' : ∀ i, i ≤ n + 1 → k i < m := fun i hi =>
    lt_of_le_of_lt (hmono i (n + 1) hi le_rfl) hkm
  -- below `jb` the new coefficients have sign `-σ` (or vanish)
  have hlow : ∀ j < jb, β j * (l j - c) * σ ≤ 0 := by
    intro j hj
    have := mul_nonpos_of_nonneg_of_nonpos (hbefore j hj) (hneg j hj).le
    nlinarith
  -- from `jb` on, products of new coefficients have the sign of products of old ones
  have hsame : ∀ a b, jb ≤ a → a < m → jb ≤ b → b < m →
      β a * (l a - c) * (β b * (l b - c)) < 0 → β a * β b < 0 := by
    intro a b ha ham hb hbm' hlt
    have hd := mul_pos (hpos a ha ham) (hpos b hb hbm')
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hd.le hh]
  have hsameσ : ∀ a, jb ≤ a → a < m → 0 < β a * (l a - c) * σ → 0 < β a * σ := by
    intro a ha ham hlt
    have hd := hpos a ha ham
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hd.le (neg_nonneg.mpr hh)]
  have hsameσ' : ∀ a, jb ≤ a → a < m → β a * (l a - c) * σ < 0 → β a * σ < 0 := by
    intro a ha ham hlt
    have hd := hpos a ha ham
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hd.le hh]
  have hk0 : β (k 0) * (l (k 0) - c) ≠ 0 := by
    intro h0
    have := halt 0 (by omega)
    simp only [h0, zero_mul, lt_self_iff_false] at this
  have hσ2 : 0 < σ * σ := mul_self_pos.mpr hσ
  -- all later indices are at least `jb` once one is
  have hlate : ∀ i, 1 ≤ i → i ≤ n + 1 → jb ≤ k 1 → jb ≤ k i := fun i h1 h2 hb =>
    le_trans hb (hmono 1 i h1 h2)
  rcases lt_or_gt_of_ne (mul_ne_zero hk0 hσ) with hn | hp
  · -- the new sequence starts with sign `-σ`
    -- its second entry has sign `σ`, so it lies beyond `jb`
    have h01 := halt 0 (by omega)
    have hk1σ : 0 < β (k 1) * (l (k 1) - c) * σ := by
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (neg_nonneg.mpr hh), hσ2]
    have hk1b : jb ≤ k 1 := by
      by_contra hh
      push Not at hh
      linarith [hlow (k 1) hh]
    have hk1m : k 1 < m := hkm' 1 (by omega)
    have hk1ne : jb < k 1 := by
      rcases Nat.eq_or_lt_of_le hk1b with e | lt
      · rw [← e] at hk1σ
        have := hpos jb le_rfl hbm
        nlinarith [mul_pos hk1σ this]
      · exact lt
    by_cases hk0b : k 0 < jb
    · -- replace `k 0` by `jb` and prepend `ja`
      refine ⟨fun i => if i = 0 then ja else if i = 1 then jb else k (i - 1), ?_, ?_, ?_⟩
      · intro i hi
        rcases i with _ | _ | i
        · simp; exact hab
        · simp; exact hk1ne
        · simp only [show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
            show i + 2 + 1 ≠ 0 by omega, show i + 2 + 1 ≠ 1 by omega, ite_false]
          have := hk (i + 1) (by omega)
          simpa [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 - 1 = i + 1 + 1 by omega]
            using this
      · simp only [show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ite_false]
        rw [show n + 2 - 1 = n + 1 by omega]
        exact hkm
      · intro i hi
        rcases i with _ | _ | i
        · simp
          nlinarith [hjb]
        · simp
          have := hsameσ (k 1) hk1b hk1m hk1σ
          nlinarith [mul_neg_of_neg_of_pos hjb this, hσ2]
        · simp only [show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
            show i + 2 + 1 ≠ 0 by omega, show i + 2 + 1 ≠ 1 by omega, ite_false]
          rw [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 - 1 = i + 1 + 1 by omega]
          exact hsame _ _ (hlate (i + 1) (by omega) (by omega) hk1b) (hkm' _ (by omega))
            (hlate (i + 1 + 1) (by omega) (by omega) hk1b) (hkm' _ (by omega))
            (halt (i + 1) (by omega))
    · -- prepend `ja`
      push Not at hk0b
      have hall : ∀ i, i ≤ n + 1 → jb ≤ k i := fun i hi => le_trans hk0b (hmono 0 i (by omega) hi)
      refine ⟨fun i => if i = 0 then ja else k (i - 1), ?_, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · simp; omega
        · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false]
          rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
          exact hk i (by omega)
      · simp only [show n + 2 ≠ 0 by omega, ite_false]
        rw [show n + 2 - 1 = n + 1 by omega]
        exact hkm
      · intro i hi
        rcases i with _ | i
        · simp
          have := hsameσ' (k 0) hk0b (hkm' 0 (by omega)) hn
          nlinarith [this]
        · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false]
          rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
          exact hsame _ _ (hall i (by omega)) (hkm' _ (by omega)) (hall (i + 1) (by omega))
            (hkm' _ (by omega)) (halt i (by omega))
  · -- the new sequence starts with sign `σ`: it starts beyond `jb`; prepend `jb`
    have hk0b : jb ≤ k 0 := by
      by_contra hh
      push Not at hh
      linarith [hlow (k 0) hh]
    have hk0m : k 0 < m := hkm' 0 (by omega)
    have hk0ne : jb < k 0 := by
      rcases Nat.eq_or_lt_of_le hk0b with e | lt
      · rw [← e] at hp
        have := hpos jb le_rfl hbm
        nlinarith [mul_pos hp this]
      · exact lt
    have hall : ∀ i, i ≤ n + 1 → jb ≤ k i := fun i hi => le_trans hk0b (hmono 0 i (by omega) hi)
    refine ⟨fun i => if i = 0 then jb else k (i - 1), ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simp; exact hk0ne
      · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false]
        rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
        exact hk i (by omega)
    · simp only [show n + 2 ≠ 0 by omega, ite_false]
      rw [show n + 2 - 1 = n + 1 by omega]
      exact hkm
    · intro i hi
      rcases i with _ | i
      · simp
        have := hsameσ (k 0) hk0b hk0m hp
        nlinarith [mul_neg_of_neg_of_pos hjb this, hσ2]
      · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false]
        rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
        exact hsame _ _ (hall i (by omega)) (hkm' _ (by omega)) (hall (i + 1) (by omega))
          (hkm' _ (by omega)) (halt i (by omega))

/-- **Laguerre's rule of signs** (alternation form). -/
theorem laguerre (n : ℕ) : ∀ (m : ℕ) (β l : ℕ → ℝ), (∀ i j, i < j → j < m → l i < l j) →
    AltF (Ex m β l) (n + 1) → AltS β m (n + 1) := by
  induction n with
  | zero =>
    intro m β l _ h
    obtain ⟨ja, jb, hab, hbm, _, hjb, _⟩ := blocks (both_signs h)
    refine ⟨fun i => if i = 0 then ja else jb, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · have : i = 0 := by omega
      subst this; simp; exact hab
    · simp; exact hbm
    · have : i = 0 := by omega
      subst this; simp
      linarith [mul_comm (β jb) (β ja)]
  | succ n ih =>
    intro m β l hl h
    obtain ⟨ja, jb, hab, hbm, hσ, hjb, hbefore⟩ := blocks (both_signs h)
    set c := (l (jb - 1) + l jb) / 2 with hc
    have hprev : l (jb - 1) < l jb := hl (jb - 1) jb (by omega) hbm
    have hneg : ∀ j < jb, l j - c < 0 := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ jb - 1 by omega) with e | lt
      · rw [e, hc]; linarith
      · have := hl j (jb - 1) lt (by omega)
        rw [hc]; linarith
    have hpos : ∀ j, jb ≤ j → j < m → 0 < l j - c := by
      intro j hj hjm
      rcases Nat.eq_or_lt_of_le hj with e | lt
      · rw [← e, hc]; linarith
      · have := hl jb j lt hjm
        rw [hc]; linarith
    have hg : AltF (Ex m β (fun j => l j - c)) (n + 1 + 1) := by
      obtain ⟨p, hp, halt⟩ := h
      refine ⟨p, hp, fun i hi => ?_⟩
      rw [Ex_shift, Ex_shift]
      have := halt i hi
      have e1 := exp_pos (-(c * p i))
      have e2 := exp_pos (-(c * p (i + 1)))
      have : exp (-(c * p i)) * Ex m β l (p i) * (exp (-(c * p (i + 1))) * Ex m β l (p (i + 1)))
          = (exp (-(c * p i)) * exp (-(c * p (i + 1)))) *
            (Ex m β l (p i) * Ex m β l (p (i + 1))) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos e1 e2) (halt i hi)
    have hd := alt_deriv (fun x => hasDerivAt_Ex m β (fun j => l j - c) x) (n + 1) hg
    have hih := ih m (fun j => β j * (l j - c)) (fun j => l j - c)
      (fun i j hij hj => by have := hl i j hij hj; linarith) hd
    exact lift hab hbm hσ hjb hbefore hneg hpos hih

/-- **End sign.** For large `τ`, `Ex m β l τ` has the sign of the last nonzero coefficient. -/
theorem eventually_sign (m : ℕ) (β l : ℕ → ℝ) (hl : ∀ i j, i < j → j < m → l i < l j)
    (js : ℕ) (hjs : js < m) (hβ : β js ≠ 0) (hz : ∀ j, js < j → j < m → β j = 0) (τ0 : ℝ) :
    ∃ τ, τ0 ≤ τ ∧ 0 < Ex m β l τ * β js := by
  set S : ℝ → ℝ := fun τ => ∑ j ∈ range m, β j * exp ((l j - l js) * τ) with hS
  have hEx : ∀ τ, Ex m β l τ = exp (l js * τ) * S τ := by
    intro τ
    simp only [Ex, hS, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show l j * τ = l js * τ + (l j - l js) * τ by ring, Real.exp_add]
    ring
  have hlim : Tendsto S atTop (𝓝 (∑ j ∈ range m, if j = js then β js else 0)) := by
    apply tendsto_finsetSum
    intro j hj
    have hjm := mem_range.mp hj
    rcases lt_trichotomy j js with hlt | heq | hgt
    · rw [ite_eq_right hlt.ne]
      have ha : l j - l js < 0 := by linarith [hl j js hlt hjs]
      have h1 : Tendsto (fun τ : ℝ => (l j - l js) * τ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg ha
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (β j)
      simpa using h2
    · subst heq
      simp
    · rw [ite_eq_right hgt.ne', hz j hgt hjm]
      simp
  rw [sum_ite_eq' (range m) js (fun _ => β js), ite_eq_left (mem_range.mpr hjs)] at hlim
  have hlim2 : Tendsto (fun τ => S τ * β js) atTop (𝓝 (β js * β js)) := hlim.mul_const _
  have hev := (hlim2.eventually (lt_mem_nhds (mul_self_pos.mpr hβ))).and (eventually_ge_atTop τ0)
  obtain ⟨τ, h1, h2⟩ := hev.exists
  refine ⟨τ, h2, ?_⟩
  rw [hEx, mul_assoc]
  exact mul_pos (exp_pos _) h1

end Laguerre

#print axioms Laguerre.alt_deriv
#print axioms Laguerre.lift
#print axioms Laguerre.laguerre
#print axioms Laguerre.eventually_sign
