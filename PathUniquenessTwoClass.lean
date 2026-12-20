import PathUniquenessNoIssuance

/-!
# Stage 396: path uniqueness with two patience classes, every γ > 1, every horizon

Setting: the stage-364 system with no issuance (`g = 0`), `IsFix N π c κ ρ` with
`c h k = b h ^ k`, where every household's patience is one of two values `bL ≤ bU`
(any number of households in each class, arbitrary non-negative weights).

Result: any two fixed points coincide, for every `0 < κ < 1` (every `γ > 1`) and every `N`.
Stage 394 needed `(γ - 1) tanh(Δ/4) < 1`; here there is no restriction on `γ` or on the spread.

Method (no contraction, no determinants). Write `a_h = π_h / T_h(0)`, `w_t = Σ_h a_h b_h^t`.
A fixed point satisfies `ρ_t^p = w_t ρ_t + G_{t+1}` with `p = 1/κ`. For two fixed points the
differences `X = ρ' - ρ`, `E_t = G'_t - G_t` obey the backward secant recursion
`E_t - w_t X_t = E_{t+1} + ρ'_t u_t`, where `u_t = Σ_h (a'_h - a_h) b_h^t`, and
`E_t - w_t X_t` has the sign of `X_t` (convexity of `x^p`, `key`). Signs therefore propagate
backwards (`back_nonneg`), a single + → − crossing of `u` gives one of `X` (`dc_prop`), and a
single crossing of `X` orders the two class valuations (`dc_compare`). Since
`a'_h - a_h = -q_h · Σ_k b_h^k X_k` with `q_h ≥ 0`, a sign case analysis forces `X = 0` (`core`).
-/

open Finset PathUniquenessNoIssuance

namespace PathUniquenessTwoClass

/-! ## Part I: sign propagation in the backward secant recursion -/

/-- Hypotheses of the backward secant recursion on dates `1..N`. -/
structure Rec (N : ℕ) (X E u r : ℕ → ℝ) : Prop where
  pos : ∀ t, 1 ≤ t → t ≤ N → 0 < r t
  last : E (N + 1) = 0
  e_nonneg : ∀ t, 1 ≤ t → t ≤ N → (0 ≤ X t ↔ 0 ≤ E t)
  e_nonpos : ∀ t, 1 ≤ t → t ≤ N → (X t ≤ 0 ↔ E t ≤ 0)
  f_nonneg : ∀ t, 1 ≤ t → t ≤ N → 0 ≤ E (t + 1) + r t * u t → 0 ≤ X t
  f_nonpos : ∀ t, 1 ≤ t → t ≤ N → E (t + 1) + r t * u t ≤ 0 → X t ≤ 0

theorem Rec.neg {N : ℕ} {X E u r : ℕ → ℝ} (h : Rec N X E u r) :
    Rec N (fun t => -X t) (fun t => -E t) (fun t => -u t) r := by
  refine ⟨h.pos, by simp [h.last], ?_, ?_, ?_, ?_⟩
  · intro t h1 h2
    simp only [neg_nonneg]
    exact h.e_nonpos t h1 h2
  · intro t h1 h2
    simp only [neg_nonpos]
    exact h.e_nonneg t h1 h2
  · intro t h1 h2 hf
    simp only [mul_neg] at hf
    simp only [neg_nonneg]
    exact h.f_nonpos t h1 h2 (by linarith)
  · intro t h1 h2 hf
    simp only [mul_neg] at hf
    simp only [neg_nonpos]
    exact h.f_nonneg t h1 h2 (by linarith)

/-- Non-negative forcing from date `s` on gives a non-negative response from `s` on. -/
theorem back_nonneg {N : ℕ} {X E u r : ℕ → ℝ} (h : Rec N X E u r) (s : ℕ) (hs : 1 ≤ s)
    (hu : ∀ k, s ≤ k → k ≤ N → 0 ≤ u k) : ∀ k, s ≤ k → k ≤ N → 0 ≤ X k := by
  suffices H : ∀ i k, N - k = i → s ≤ k → k ≤ N → 0 ≤ X k from
    fun k h1 h2 => H _ k rfl h1 h2
  intro i
  induction i with
  | zero =>
    intro k hi h1 h2
    have hE : E (k + 1) = 0 := by rw [show k + 1 = N + 1 by omega]; exact h.last
    apply h.f_nonneg k (by omega) h2
    have := mul_nonneg (h.pos k (by omega) h2).le (hu k h1 h2)
    linarith
  | succ i ih =>
    intro k hi h1 h2
    have hX1 := ih (k + 1) (by omega) (by omega) (by omega)
    have hE1 := (h.e_nonneg (k + 1) (by omega) (by omega)).mp hX1
    apply h.f_nonneg k (by omega) h2
    have := mul_nonneg (h.pos k (by omega) h2).le (hu k h1 h2)
    linarith

theorem back_nonpos {N : ℕ} {X E u r : ℕ → ℝ} (h : Rec N X E u r) (s : ℕ) (hs : 1 ≤ s)
    (hu : ∀ k, s ≤ k → k ≤ N → u k ≤ 0) : ∀ k, s ≤ k → k ≤ N → X k ≤ 0 := by
  intro k h1 h2
  have := back_nonneg h.neg s hs (fun k h1 h2 => by simp only [neg_nonneg]; exact hu k h1 h2)
    k h1 h2
  simpa using this

/-- "Down-crossing" on dates `1..N`: once an entry is positive, every earlier entry is `≥ 0`. -/
def DC (N : ℕ) (X : ℕ → ℝ) : Prop :=
  ∀ s t, 1 ≤ s → s < t → t ≤ N → 0 < X t → 0 ≤ X s

/-- A down-crossing forcing gives a down-crossing response. -/
theorem dc_prop {N : ℕ} {X E u r : ℕ → ℝ} (h : Rec N X E u r) (hu : DC N u) : DC N X := by
  intro s t hs hst htN hXt
  have hk : ∃ k, t ≤ k ∧ k ≤ N ∧ 0 < u k := by
    by_contra hne
    push Not at hne
    have := back_nonpos h t (by omega) (fun k h1 h2 => hne k h1 h2) t le_rfl htN
    linarith
  obtain ⟨k, htk, hkN, huk⟩ := hk
  have hu' : ∀ j, s ≤ j → j ≤ t → 0 ≤ u j := by
    intro j h1 h2
    rcases lt_or_eq_of_le (le_trans h2 htk) with hjk | hjk
    · exact hu j k (by omega) hjk hkN huk
    · rw [hjk]; exact huk.le
  suffices H : ∀ i j, t - j = i → s ≤ j → j ≤ t → 0 ≤ X j from H _ s rfl le_rfl hst.le
  intro i
  induction i with
  | zero =>
    intro j hi h1 h2
    have : j = t := by omega
    rw [this]; exact hXt.le
  | succ i ih =>
    intro j hi h1 h2
    have hX1 := ih (j + 1) (by omega) (by omega) (by omega)
    have hE1 := (h.e_nonneg (j + 1) (by omega) (by omega)).mp hX1
    apply h.f_nonneg j (by omega) (by omega)
    have := mul_nonneg (h.pos j (by omega) (by omega)).le (hu' j h1 h2)
    linarith

/-- A down-crossing `X` (with `X 0 = 0`) cannot have a non-positive valuation at the lower
discount factor and a positive one at the higher factor. -/
theorem dc_compare {N : ℕ} {X : ℕ → ℝ} (hX0 : X 0 = 0) (hX : DC N X) {bL bU : ℝ}
    (hL : 0 < bL) (hLU : bL ≤ bU)
    (hD : ∑ k ∈ Ico 0 (N + 1), bL ^ k * X k ≤ 0) :
    ∑ k ∈ Ico 0 (N + 1), bU ^ k * X k ≤ 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = bU / bL := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact (one_le_div hL).mpr hLU
  have hbU : ∀ k : ℕ, bU ^ k = q ^ k * bL ^ k := by
    intro k; rw [← mul_pow, hq, div_mul_cancel₀ _ hL.ne']
  by_cases hpos : ∃ k ∈ Ico 0 (N + 1), 0 < X k
  · have hS : ((Ico 0 (N + 1)).filter (fun k => 0 < X k)).Nonempty := by
      obtain ⟨k, hk, hk'⟩ := hpos
      exact ⟨k, mem_filter.mpr ⟨hk, hk'⟩⟩
    obtain ⟨τ, hτd⟩ : ∃ τ, τ = ((Ico 0 (N + 1)).filter (fun k => 0 < X k)).max' hS := ⟨_, rfl⟩
    have hτS : τ ∈ (Ico 0 (N + 1)).filter (fun k => 0 < X k) := by
      rw [hτd]; exact max'_mem _ hS
    have hτ := mem_filter.mp hτS
    have hτN : τ ≤ N := by have := (mem_Ico.mp hτ.1).2; omega
    have hterm : ∀ k ∈ Ico 0 (N + 1), bU ^ k * X k ≤ q ^ τ * (bL ^ k * X k) := by
      intro k hk
      have hkN : k ≤ N := by have := (mem_Ico.mp hk).2; omega
      rw [hbU k]
      have hbk : 0 ≤ bL ^ k := pow_nonneg hL.le k
      rcases lt_trichotomy (X k) 0 with hneg | hzero | hp
      · have hτk : τ ≤ k := by
          by_contra hlt
          push Not at hlt
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, hX0] at hneg
            exact lt_irrefl _ hneg
          have := hX k τ hk1 hlt hτN hτ.2
          linarith
        have hqq : q ^ τ ≤ q ^ k := pow_le_pow_right₀ hq1 hτk
        have h2 : bL ^ k * X k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbk hneg.le
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqq) h2]
      · rw [hzero]; simp
      · have hkτ : k ≤ τ := by
          rw [hτd]; exact le_max' _ k (mem_filter.mpr ⟨hk, hp⟩)
        have hqq : q ^ k ≤ q ^ τ := pow_le_pow_right₀ hq1 hkτ
        have h2 : 0 ≤ bL ^ k * X k := mul_nonneg hbk hp.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hqq) h2]
    calc ∑ k ∈ Ico 0 (N + 1), bU ^ k * X k
        ≤ ∑ k ∈ Ico 0 (N + 1), q ^ τ * (bL ^ k * X k) := sum_le_sum hterm
      _ = q ^ τ * ∑ k ∈ Ico 0 (N + 1), bL ^ k * X k := by rw [mul_sum]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) τ) hD
  · push Not at hpos
    exact sum_nonpos fun k hk =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_trans hL.le hLU) k) (hpos k hk)

/-- Two exponentials with weights of opposite sign (`α ≥ 0 ≥ β`, `bL ≤ bU`) cross at most once,
from `+` to `-`. -/
theorem two_dc {N : ℕ} {u : ℕ → ℝ} {α β bL bU : ℝ} (hL : 0 < bL) (hLU : bL ≤ bU)
    (hα : 0 ≤ α) (_hβ : β ≤ 0) (hu : ∀ t, u t = α * bL ^ t + β * bU ^ t) : DC N u := by
  intro s t hs hst htN hut
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  rw [hu, pow_add, pow_add] at hut
  rw [hu]
  have hd : bL ^ d ≤ bU ^ d := pow_le_pow_left₀ hL.le hLU d
  have hs1 : 0 ≤ α * bL ^ s := mul_nonneg hα (pow_nonneg hL.le s)
  by_contra hneg
  push Not at hneg
  have h1 : α * bL ^ s * bL ^ d ≤ α * bL ^ s * bU ^ d := mul_le_mul_of_nonneg_left hd hs1
  have h2 : (α * bL ^ s + β * bU ^ s) * bU ^ d < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hU d)
  nlinarith

theorem val_nonneg {N : ℕ} {X : ℕ → ℝ} (hX0 : X 0 = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hX : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ X k) : 0 ≤ ∑ k ∈ Ico 0 (N + 1), β ^ k * X k := by
  refine sum_nonneg fun k hk => mul_nonneg (pow_nonneg hβ k) ?_
  have hkN : k ≤ N := by have := (mem_Ico.mp hk).2; omega
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, hX0]
  · exact hX k h0 hkN

theorem val_nonpos {N : ℕ} {X : ℕ → ℝ} (hX0 : X 0 = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hX : ∀ k, 1 ≤ k → k ≤ N → X k ≤ 0) : ∑ k ∈ Ico 0 (N + 1), β ^ k * X k ≤ 0 := by
  refine sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ k) ?_
  have hkN : k ≤ N := by have := (mem_Ico.mp hk).2; omega
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, hX0]
  · exact hX k h0 hkN

/-- **Core.** Backward secant recursion whose forcing is generated by two patience classes
with feedback `a'_h - a_h = -q_h · (valuation of X at b_h)`, `q_h ≥ 0`: then `X = 0`. -/
theorem core {N : ℕ} {X E u r : ℕ → ℝ} (h : Rec N X E u r) (hX0 : X 0 = 0)
    {bL bU QL QU DL DU : ℝ} (hL : 0 < bL) (hLU : bL ≤ bU) (hQL : 0 ≤ QL) (hQU : 0 ≤ QU)
    (hDL : DL = ∑ k ∈ Ico 0 (N + 1), bL ^ k * X k)
    (hDU : DU = ∑ k ∈ Ico 0 (N + 1), bU ^ k * X k)
    (hu : ∀ t, u t = -(QL * DL) * bL ^ t + -(QU * DU) * bU ^ t) :
    ∀ t, 1 ≤ t → t ≤ N → X t = 0 := by
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  -- if both valuations vanish, the forcing vanishes and so does `X`
  have finish : DL = 0 → DU = 0 → ∀ t, 1 ≤ t → t ≤ N → X t = 0 := by
    intro h1 h2 t ht1 ht2
    have hu0 : ∀ k, u k = 0 := fun k => by rw [hu, h1, h2]; ring
    have a := back_nonneg h 1 le_rfl (fun k _ _ => (hu0 k).ge) t ht1 ht2
    have b := back_nonpos h 1 le_rfl (fun k _ _ => (hu0 k).le) t ht1 ht2
    linarith
  -- forcing of one sign gives valuations of that sign
  have pos_case : (∀ k, 0 ≤ u k) → 0 ≤ DL ∧ 0 ≤ DU := by
    intro hu0
    have hX := back_nonneg h 1 le_rfl (fun k _ _ => hu0 k)
    exact ⟨hDL ▸ val_nonneg hX0 hL.le hX, hDU ▸ val_nonneg hX0 hU.le hX⟩
  have neg_case : (∀ k, u k ≤ 0) → DL ≤ 0 ∧ DU ≤ 0 := by
    intro hu0
    have hX := back_nonpos h 1 le_rfl (fun k _ _ => hu0 k)
    exact ⟨hDL ▸ val_nonpos hX0 hL.le hX, hDU ▸ val_nonpos hX0 hU.le hX⟩
  have hbLt : ∀ t : ℕ, 0 ≤ bL ^ t := fun t => pow_nonneg hL.le t
  have hbUt : ∀ t : ℕ, 0 ≤ bU ^ t := fun t => pow_nonneg hU.le t
  apply finish
  · -- DL = 0
    rcases le_total DL 0 with hl | hl <;> rcases le_total DU 0 with hv | hv
    · have := (pos_case fun k => by
        rw [hu]
        have := mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQL hl)) (hbLt k)
        have := mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQU hv)) (hbUt k)
        linarith).1
      linarith
    · -- DL ≤ 0 ≤ DU: single + → − crossing
      have hdc : DC N u := two_dc hL hLU
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQL hl))
        (neg_nonpos.mpr (mul_nonneg hQU hv)) hu
      have hDU0 : DU ≤ 0 := hDU ▸ dc_compare hX0 (dc_prop h hdc) hL hLU (hDL ▸ hl)
      have hDU' : DU = 0 := le_antisymm hDU0 hv
      have := (pos_case fun k => by
        rw [hu, hDU']
        have := mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQL hl)) (hbLt k)
        simp only [mul_zero, neg_zero, zero_mul, add_zero]
        exact this).1
      linarith
    · -- 0 ≤ DL, DU ≤ 0: mirror
      have hdc : DC N (fun t => -u t) := two_dc hL hLU (α := QL * DL) (β := QU * DU)
        (mul_nonneg hQL hl) (mul_nonpos_of_nonneg_of_nonpos hQU hv)
        (fun t => by rw [hu]; ring)
      have hX0' : (fun t => -X t) 0 = 0 := by simp [hX0]
      have hcmp := dc_compare hX0' (dc_prop h.neg hdc) hL hLU (by
        simp only [mul_neg, sum_neg_distrib, neg_nonpos]
        rw [← hDL]; exact hl)
      simp only [mul_neg, sum_neg_distrib, neg_nonpos] at hcmp
      have hDU' : DU = 0 := le_antisymm hv (hDU ▸ hcmp)
      have := (neg_case fun k => by
        rw [hu, hDU']
        have := mul_nonneg (mul_nonneg hQL hl) (hbLt k)
        simp only [mul_zero, neg_zero, zero_mul, add_zero, neg_mul]
        linarith).1
      linarith
    · have := (neg_case fun k => by
        rw [hu]
        have := mul_nonneg (mul_nonneg hQL hl) (hbLt k)
        have := mul_nonneg (mul_nonneg hQU hv) (hbUt k)
        simp only [neg_mul]
        linarith).1
      linarith
  · -- DU = 0
    rcases le_total DL 0 with hl | hl <;> rcases le_total DU 0 with hv | hv
    · have := (pos_case fun k => by
        rw [hu]
        have := mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQL hl)) (hbLt k)
        have := mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQU hv)) (hbUt k)
        linarith).2
      linarith
    · have hdc : DC N u := two_dc hL hLU
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hQL hl))
        (neg_nonpos.mpr (mul_nonneg hQU hv)) hu
      have hDU0 : DU ≤ 0 := hDU ▸ dc_compare hX0 (dc_prop h hdc) hL hLU (hDL ▸ hl)
      linarith
    · have hdc : DC N (fun t => -u t) := two_dc hL hLU (α := QL * DL) (β := QU * DU)
        (mul_nonneg hQL hl) (mul_nonpos_of_nonneg_of_nonpos hQU hv)
        (fun t => by rw [hu]; ring)
      have hX0' : (fun t => -X t) 0 = 0 := by simp [hX0]
      have hcmp := dc_compare hX0' (dc_prop h.neg hdc) hL hLU (by
        simp only [mul_neg, sum_neg_distrib, neg_nonpos]
        rw [← hDL]; exact hl)
      simp only [mul_neg, sum_neg_distrib, neg_nonpos] at hcmp
      exact le_antisymm hv (hDU ▸ hcmp)
    · have := (neg_case fun k => by
        rw [hu]
        have := mul_nonneg (mul_nonneg hQL hl) (hbLt k)
        have := mul_nonneg (mul_nonneg hQU hv) (hbUt k)
        simp only [neg_mul]
        linarith).2
      linarith

/-! ## Part II: the convexity sign lemma -/

/-- If `w·x ≤ x^p` (`p > 1`), then `y^p - x^p - w (y - x)` has the sign of `y - x`. -/
theorem key {x y w p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) (hw : w * x ≤ x ^ p) :
    (0 ≤ y ^ p - x ^ p - w * (y - x) → x ≤ y) ∧ (y ^ p - x ^ p - w * (y - x) ≤ 0 → y ≤ x) := by
  have hxp : x ^ p = x * x ^ (p - 1) := by
    rw [Real.rpow_sub_one hx.ne']; field_simp
  have hyp : y ^ p = y * y ^ (p - 1) := by
    rw [Real.rpow_sub_one hy.ne']; field_simp
  have hw' : w ≤ x ^ (p - 1) := by
    have : w * x ≤ x ^ (p - 1) * x := by rw [mul_comm (x ^ (p - 1)), ← hxp]; exact hw
    exact le_of_mul_le_mul_right this hx
  have hid : y ^ p - x ^ p - w * (y - x)
      = y * (y ^ (p - 1) - x ^ (p - 1)) + (x ^ (p - 1) - w) * (y - x) := by
    rw [hxp, hyp]; ring
  have hp1 : 0 < p - 1 := by linarith
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : y ^ (p - 1) < x ^ (p - 1) := Real.rpow_lt_rpow hy.le hlt hp1
    have h2 : y * (y ^ (p - 1) - x ^ (p - 1)) < 0 := mul_neg_of_pos_of_neg hy (by linarith)
    have h3 : (x ^ (p - 1) - w) * (y - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : x ^ (p - 1) < y ^ (p - 1) := Real.rpow_lt_rpow hx.le hlt hp1
    have h2 : 0 < y * (y ^ (p - 1) - x ^ (p - 1)) := mul_pos hy (by linarith)
    have h3 : 0 ≤ (x ^ (p - 1) - w) * (y - x) := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ## Part III: two patience classes -/

variable {H : Type*} [Fintype H]

theorem Tc_step (N : ℕ) (c₀ ρ : ℕ → ℝ) {t : ℕ} (ht : t ≤ N) :
    Tc N c₀ ρ t = c₀ t * ρ t + Tc N c₀ ρ (t + 1) := by
  unfold Tc
  rw [sum_eq_sum_Ico_succ_bot (by omega)]

theorem Tc_end (N : ℕ) (c₀ ρ : ℕ → ℝ) : Tc N c₀ ρ (N + 1) = 0 := by
  simp [Tc]

/-- **Stage 396, abstract form.** Two patience classes `bL ≤ bU`, any `0 < κ < 1`,
any horizon: the fixed point of the stage-364 system is unique. -/
theorem unique_fix_two (N : ℕ) (π b : H → ℝ) (bL bU : ℝ) (hL : 0 < bL) (hLU : bL ≤ bU)
    (hb : ∀ h, b h = bL ∨ b h = bU) (hπ : ∀ h, 0 ≤ π h) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ρ ρ' : ℕ → ℝ) (hf : IsFix N π (fun h k => b h ^ k) κ ρ)
    (hf' : IsFix N π (fun h k => b h ^ k) κ ρ') :
    ∀ k ≤ N, ρ' k = ρ k := by
  obtain ⟨h0, hρ, hfix⟩ := hf
  obtain ⟨h0', hρ', hfix'⟩ := hf'
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  have hbpos : ∀ h, 0 < b h := fun h => by rcases hb h with e | e <;> rw [e] <;> assumption
  have hc : ∀ h k, 0 ≤ (fun h k => b h ^ k) h k := fun h k => pow_nonneg (hbpos h).le k
  have hc0 : ∀ h, 0 < (fun h (k : ℕ) => b h ^ k) h 0 := fun h => by simp
  -- valuations and weights
  obtain ⟨Y, hYd⟩ : ∃ Y : H → ℝ, Y = fun h => Tc N (fun k => b h ^ k) ρ 0 := ⟨_, rfl⟩
  obtain ⟨Y', hYd'⟩ : ∃ Y' : H → ℝ, Y' = fun h => Tc N (fun k => b h ^ k) ρ' 0 := ⟨_, rfl⟩
  have hY : ∀ h, 0 < Y h := fun h => by rw [hYd]; exact Tc_pos (hc h) (hc0 h) ρ hρ
  have hY' : ∀ h, 0 < Y' h := fun h => by rw [hYd']; exact Tc_pos (hc h) (hc0 h) ρ' hρ'
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → ℝ, W = fun t => ∑ h, π h / Y h * b h ^ t := ⟨_, rfl⟩
  obtain ⟨W', hWd'⟩ : ∃ W' : ℕ → ℝ, W' = fun t => ∑ h, π h / Y' h * b h ^ t := ⟨_, rfl⟩
  -- one backward step of `G`
  have hGstep : ∀ (σ : ℕ → ℝ) (Z V : ℕ → ℝ) (YY : H → ℝ),
      (YY = fun h => Tc N (fun k => b h ^ k) σ 0) →
      (V = fun t => ∑ h, π h / YY h * b h ^ t) →
      ∀ t ≤ N, G N π (fun h k => b h ^ k) σ t
        = V t * σ t + G N π (fun h k => b h ^ k) σ (t + 1) := by
    intro σ Z V YY hYY hV t ht
    unfold G
    rw [hV, hYY]
    simp only
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [Tc_step N _ σ ht]
    ring
  have hG1 := hGstep ρ ρ W Y hYd hWd
  have hG1' := hGstep ρ' ρ' W' Y' hYd' hWd'
  have hGend : ∀ σ : ℕ → ℝ, G N π (fun h k => b h ^ k) σ (N + 1) = 0 := by
    intro σ; unfold G; simp [Tc_end]
  -- powers
  set p := κ⁻¹ with hpd
  have hp : 1 < p := (one_lt_inv₀ hκ0).mpr hκ1
  have hpow : ∀ (σ : ℕ → ℝ), (∀ k ≤ N, 0 < σ k) →
      (∀ t, 1 ≤ t → t ≤ N → σ t = G N π (fun h k => b h ^ k) σ t ^ κ) →
      ∀ t, 1 ≤ t → t ≤ N → σ t ^ p = G N π (fun h k => b h ^ k) σ t := by
    intro σ hσ hfx t h1 h2
    rw [hfx t h1 h2]
    exact Real.rpow_rpow_inv (G_nonneg hπ hc σ hσ t) hκ0.ne'
  have hP := hpow ρ hρ hfix
  have hP' := hpow ρ' hρ' hfix'
  -- the recursion data
  set X : ℕ → ℝ := fun t => ρ' t - ρ t with hX
  set E : ℕ → ℝ := fun t =>
    G N π (fun h k => b h ^ k) ρ' t - G N π (fun h k => b h ^ k) ρ t with hE
  set u : ℕ → ℝ := fun t => W' t - W t with hu
  have hrec : Rec N X E u ρ' := by
    refine ⟨fun t _ h2 => hρ' t h2, by simp only [hE, hGend]; ring, ?_, ?_, ?_, ?_⟩
    · intro t h1 h2
      simp only [hX, hE, sub_nonneg]
      rw [← hP t h1 h2, ← hP' t h1 h2]
      exact (Real.rpow_le_rpow_iff (hρ t h2).le (hρ' t h2).le (by linarith)).symm
    · intro t h1 h2
      simp only [hX, hE, sub_nonpos]
      rw [← hP t h1 h2, ← hP' t h1 h2]
      exact (Real.rpow_le_rpow_iff (hρ' t h2).le (hρ t h2).le (by linarith)).symm
    · intro t h1 h2 hf
      have hw : W t * ρ t ≤ ρ t ^ p := by
        rw [hP t h1 h2, hG1 t h2]
        linarith [G_nonneg hπ hc ρ hρ (t + 1)]
      have hid : E (t + 1) + ρ' t * u t = ρ' t ^ p - ρ t ^ p - W t * (ρ' t - ρ t) := by
        simp only [hE, hu]
        rw [hP t h1 h2, hP' t h1 h2, hG1 t h2, hG1' t h2]
        ring
      rw [hid] at hf
      simp only [hX, sub_nonneg]
      exact (key (hρ t h2) (hρ' t h2) hp hw).1 hf
    · intro t h1 h2 hf
      have hw : W t * ρ t ≤ ρ t ^ p := by
        rw [hP t h1 h2, hG1 t h2]
        linarith [G_nonneg hπ hc ρ hρ (t + 1)]
      have hid : E (t + 1) + ρ' t * u t = ρ' t ^ p - ρ t ^ p - W t * (ρ' t - ρ t) := by
        simp only [hE, hu]
        rw [hP t h1 h2, hP' t h1 h2, hG1 t h2, hG1' t h2]
        ring
      rw [hid] at hf
      simp only [hX, sub_nonpos]
      exact (key (hρ t h2) (hρ' t h2) hp hw).2 hf
  -- the forcing in terms of the two class valuations
  have hX0 : X 0 = 0 := by simp only [hX, h0, h0', sub_self]
  set D : ℝ → ℝ := fun β => ∑ k ∈ Ico 0 (N + 1), β ^ k * X k with hD
  have hYdiff : ∀ h, Y' h - Y h = D (b h) := by
    intro h
    simp only [hYd, hYd', hD, hX, Tc]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  set q : H → ℝ := fun h => π h / (Y h * Y' h) with hq
  have hqnn : ∀ h, 0 ≤ q h := fun h => div_nonneg (hπ h) (mul_pos (hY h) (hY' h)).le
  have hda : ∀ h, π h / Y' h - π h / Y h = -(q h * D (b h)) := by
    intro h
    rw [← hYdiff h]
    simp only [hq]
    have h1 := (hY h).ne'
    have h2 := (hY' h).ne'
    field_simp
    ring
  have hu_sum : ∀ t, u t = ∑ h, -(q h * D (b h)) * b h ^ t := by
    intro t
    simp only [hu, hWd, hWd']
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← hda h]
    ring
  set SL := univ.filter (fun h : H => b h = bL) with hSL
  set SU := univ.filter (fun h : H => ¬ b h = bL) with hSU
  have hu2 : ∀ t, u t = -((∑ h ∈ SL, q h) * D bL) * bL ^ t
      + -((∑ h ∈ SU, q h) * D bU) * bU ^ t := by
    intro t
    rw [hu_sum t, ← sum_filter_add_sum_filter_not univ (fun h : H => b h = bL)]
    have e1 : ∑ h ∈ SL, -(q h * D (b h)) * b h ^ t
        = ∑ h ∈ SL, q h * (-(D bL) * bL ^ t) :=
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]; ring
    have e2 : ∑ h ∈ SU, -(q h * D (b h)) * b h ^ t
        = ∑ h ∈ SU, q h * (-(D bU) * bU ^ t) :=
      sum_congr rfl fun h hh => by
        rw [(hb h).resolve_left (mem_filter.mp hh).2]; ring
    rw [e1, e2, ← sum_mul, ← sum_mul]
    ring
  have hcore := core hrec hX0 hL hLU (sum_nonneg fun h _ => hqnn h)
    (sum_nonneg fun h _ => hqnn h) rfl rfl hu2
  intro k hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, h0, h0']
  · have := hcore k hk0 hk
    simp only [hX] at this
    linarith

/-! ## The model -/

/-- **Stage 396.** No issuance, every household's patience is `bL` or `bU`
(`0 < bL ≤ bU`, any number of households of each kind), any `γ > 1`, any horizon `N`:
any two equilibria with positive returns coincide at every date. -/
theorem unique_noissuance_two (σ c γ bL bU : ℝ) (b x0 : H → ℝ)
    (hγ1 : 1 < γ) (hL : 0 < bL) (hLU : bL ≤ bU) (hb : ∀ h, b h = bL ∨ b h = bU)
    (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hb0 : ∀ h, 0 ≤ b h := fun h => by
    rcases hb h with e | e <;> rw [e] <;> linarith
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fix_two N x0 b bL bU hL hLU hb hx0 ((γ - 1) / γ) (div_pos (by linarith) hγ0)
    (by rw [div_lt_one hγ0]; linarith) _ _
    (eq_to_fix σ c γ b x0 hb0 N x Q he hQ) (eq_to_fix σ c γ b x0 hb0 N x' Q' he' hQ')

/-- Non-vacuity witness for `unique_noissuance_two`: `σ = 2`, `c = 6 / 7`, `γ = 4`, two patience classes
`![1, 4]` with `bL = 1`, `bU = 4`, horizon `N = 1`, starting
distribution `![9 / 32, 3 / 32]` and the explicit equilibrium with
return `16`, saving rates `![1 / 9, 1 / 3]`, aggregate saving `1 / 16`
and date-`1` distribution `![1 / 2, 1 / 2]`.
Every hypothesis is checked, this equilibrium is verified, and the
headline is applied against an arbitrary second equilibrium with
positive returns. -/
theorem witness_unique_noissuance_two :
    (1 < (4 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 4) ∧
    (∀ h : Fin 2, (![1, 4] : Fin 2 → ℝ) h = 1 ∨ (![1, 4] : Fin 2 → ℝ) h = 4) ∧
    (∀ h : Fin 2, 0 ≤ (![9 / 32, 3 / 32] : Fin 2 → ℝ) h) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ) (![9 / 32, 3 / 32] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![9 / 32, 3 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) t) ∧
    ∀ (x' : ℕ → Fin 2 → ℝ) (Q' : ℕ → ℝ),
      IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ) (![9 / 32, 3 / 32] : Fin 2 → ℝ) 1
        x' Q' →
      (∀ t : ℕ, t < 1 → 0 < Q' t) →
      (∀ t : ℕ, t < 1 → (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) t = Q' t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![9 / 32, 3 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) t = x' t := by
  have hex : ex (4 : ℝ) = -3 / 4 := by norm_num [ex]
  have hpow : (16 : ℝ) ^ (-3 / 4 : ℝ) = 1 / 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (-3 / 4) = -3 by norm_num,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsav : savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0 =
      (![1 / 9, 1 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (1 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 9, 1 / 3] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (4 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (4 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 9, 1 / 3] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hE : IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ)
      (![9 / 32, 3 / 32] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![9 / 32, 3 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0) (![9 / 32, 3 / 32] : Fin 2 → ℝ)
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (16 : ℝ) = 1 / B (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0)
        (![9 / 32, 3 / 32] : Fin 2 → ℝ)
      rw [hsav]
      norm_num [B, Fin.sum_univ_two]
  have hQ : ∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) t :=
    fun t ht => by interval_cases t <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, hE, hQ, fun x' Q' hE' hQ' => ?_⟩
  exact unique_noissuance_two (2 : ℝ) (6 / 7) 4 1 4 (![1, 4] : Fin 2 → ℝ) (![9 / 32, 3 / 32] : Fin 2 → ℝ) (by norm_num) (by norm_num)
    (by norm_num) (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) 1 _ x' _ Q' hE hE' hQ hQ'

/-- NEGATIVE for `unique_noissuance_two`, dropping the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h`. The same economy with signed starting
distribution `![51 / 14, -115 / 112]` satisfies every other hypothesis
and has two equilibria with positive returns: return `16` with saving
rates `![1 / 9, 1 / 3]` and aggregate saving `1 / 16`, and return `1`
with saving rates `![1 / 2, 4 / 5]` and aggregate saving `1`. So uniqueness of the return fails. -/
theorem unique_noissuance_two_NEGATIVE :
    (1 < (4 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 4) ∧
    (∀ h : Fin 2, (![1, 4] : Fin 2 → ℝ) h = 1 ∨ (![1, 4] : Fin 2 → ℝ) h = 4) ∧
    ¬ (∀ h : Fin 2, 0 ≤ (![51 / 14, -115 / 112] : Fin 2 → ℝ) h) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ) (![51 / 14, -115 / 112] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![51 / 28, -23 / 28] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ) (![51 / 14, -115 / 112] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![136 / 21, -115 / 21] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) t) ∧
    ¬ ((∀ t : ℕ, t < 1 → (fun _ : ℕ => (1 : ℝ)) t = (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![51 / 28, -23 / 28] : Fin 2 → ℝ)) t = (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![136 / 21, -115 / 21] : Fin 2 → ℝ)) t) := by
  have hex : ex (4 : ℝ) = -3 / 4 := by norm_num [ex]
  have hpow : (16 : ℝ) ^ (-3 / 4 : ℝ) = 1 / 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (-3 / 4) = -3 by norm_num,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsavB : savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0 =
      (![1 / 2, 4 / 5] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (1 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (1 : ℝ) * (1 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 2, 4 / 5] : Fin 2 → ℝ) 0
      norm_num [hex]
    · show (4 : ℝ) * (1 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (4 : ℝ) * (1 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 2, 4 / 5] : Fin 2 → ℝ) 1
      norm_num [hex]
  have hEB : IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ)
      (![51 / 14, -115 / 112] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![51 / 28, -23 / 28] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![51 / 28, -23 / 28] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0) (![51 / 14, -115 / 112] : Fin 2 → ℝ)
      rw [hsavB]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (1 : ℝ) = 1 / B (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0)
        (![51 / 14, -115 / 112] : Fin 2 → ℝ)
      rw [hsavB]
      norm_num [B, Fin.sum_univ_two]
  have hsavA : savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0 =
      (![1 / 9, 1 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (1 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 9, 1 / 3] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (4 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0) /
          (1 + (4 : ℝ) * (16 : ℝ) ^ ex (4) * (1 + 0)) =
        (![1 / 9, 1 / 3] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hEA : IsEqN (0 : ℝ) 2 (6 / 7) (4) (![1, 4] : Fin 2 → ℝ)
      (![51 / 14, -115 / 112] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![51 / 14, -115 / 112] : Fin 2 → ℝ) else (![136 / 21, -115 / 21] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![136 / 21, -115 / 21] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0) (![51 / 14, -115 / 112] : Fin 2 → ℝ)
      rw [hsavA]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (16 : ℝ) = 1 / B (savN (4 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (16 : ℝ) else 1) 0)
        (![51 / 14, -115 / 112] : Fin 2 → ℝ)
      rw [hsavA]
      norm_num [B, Fin.sum_univ_two]
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by have h1 := h 1; norm_num at h1, hEB, hEA,
    fun t ht => by interval_cases t <;> norm_num,
    fun t ht => by interval_cases t <;> norm_num, fun h => ?_⟩
  have h0 := h.1 0 (by norm_num)
  norm_num at h0

end PathUniquenessTwoClass

#print axioms PathUniquenessTwoClass.back_nonneg
#print axioms PathUniquenessTwoClass.dc_prop
#print axioms PathUniquenessTwoClass.dc_compare
#print axioms PathUniquenessTwoClass.two_dc
#print axioms PathUniquenessTwoClass.core
#print axioms PathUniquenessTwoClass.key
#print axioms PathUniquenessTwoClass.unique_fix_two
#print axioms PathUniquenessTwoClass.unique_noissuance_two
#print axioms PathUniquenessTwoClass.witness_unique_noissuance_two
#print axioms PathUniquenessTwoClass.unique_noissuance_two_NEGATIVE
