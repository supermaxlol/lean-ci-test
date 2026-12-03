import ManyThreshold

/-! Stage 593: the exact equalisation boundary for any number of households.

Power costs `g(k) = (b k)^r`, payout rule `k_i = lam + (1 − lam) x_i`, `n ≥ 2` households, `m = n − 1`,
and the one-leader map `q(ρ) = (ρ + lam m)/(1 + lam (m − 1) + lam ρ)` of stage 590.

**Theorem (`power_exact`).** Every share tends to `1/n` from every positive start if and only if
`q(ρ)^r < ρ` for every `ρ > 1`.

Equivalently, since `q(ρ) > 1` for `ρ > 1`, if and only if `r < log ρ / log q(ρ)` for every `ρ > 1`.
The boundary is the one-dimensional infimum `inf_{ρ>1} log ρ / log q(ρ)`, and at the infimum the
condition holds exactly when the infimum is not attained.

Necessity is stage 590: a `ρ > 1` with `ρ ≤ q(ρ)^r` is a trap ratio, and a start with that lead
never equalises (`ManyTrap.not_equalise_of_trap`).

Sufficiency for `r < 1` is stage 589. For `r ≥ 1` it is a squeeze on the smallest share:
(i) `chord`, `sum_bound`: by convexity, if every share is at least `ℓ < 1/n`, total payouts are at
    most `G(1 − mℓ) + m G(ℓ)` (one household at the largest share the floor allows, the rest at the
    floor), where `G(ℓ) = (b (lam + (1 − lam) ℓ))^r`.
(ii) `lift`: each household receives at least `G(ℓ)` per date, so the floor rises from `ℓ` to
     anything below `F(ℓ) = G(ℓ)/(G(1 − mℓ) + m G(ℓ))`.
(iii) `lt_F`: `F(ℓ) > ℓ` on `[0, 1/n)` is the same as `q(ρ)^r < ρ` at `ρ = (1 − mℓ)/ℓ`.
(iv) `eventually_all`: the best eventual floor is therefore `1/n` (a supremum argument using the
     continuity of `F`), and `squeeze_tendsto` turns floors close to `1/n` into convergence.

For `n = 2` this gives the knife-edge result of stages 587–588 again. For `n ≥ 3` it closes the
bracket of stages 590–591: the boundary is the infimum above, and it sits strictly between
`(1 + lam)/(1 − lam)` and `rstar`. Numerically, for `n = 3` and `lam = 0.3` it is 2.2098. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ManyExact
open HoldingsFeedback (x)
open MixedGeneralLimit (kf gstep kf_ge kf_mono)
open ManyTrap (mm)

/-- One household's payout at share `ℓ`. -/
def G (b r lam ℓ : ℝ) : ℝ := (b * kf lam ℓ) ^ r

/-- The floor map. -/
def Fm (b r lam m ℓ : ℝ) : ℝ := G b r lam ℓ / (G b r lam (1 - m * ℓ) + m * G b r lam ℓ)

variable {b r lam : ℝ}

theorem kf_pos (hl0 : 0 < lam) (hl1 : lam < 1) {ℓ : ℝ} (h0 : 0 ≤ ℓ) : 0 < kf lam ℓ :=
  lt_of_lt_of_le hl0 (kf_ge hl1.le h0)

theorem G_pos (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1) {ℓ : ℝ} (h0 : 0 ≤ ℓ) :
    0 < G b r lam ℓ :=
  Real.rpow_pos_of_pos (mul_pos hb (kf_pos hl0 hl1 h0)) r

theorem G_mono (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1) {ℓ y : ℝ}
    (h0 : 0 ≤ ℓ) (h : ℓ ≤ y) : G b r lam ℓ ≤ G b r lam y :=
  Real.rpow_le_rpow (mul_nonneg hb.le (kf_pos hl0 hl1 h0).le)
    (mul_le_mul_of_nonneg_left (kf_mono hl1.le h) hb.le) hr

theorem G_continuous (hr : 0 ≤ r) : Continuous (G b r lam) := by
  unfold G kf
  exact (Real.continuous_rpow_const hr).comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))

/-- (i) Convexity: `G` lies below its chord on `[ℓ, X]`. -/
theorem chord (hb : 0 < b) (hr1 : 1 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1) {ℓ X y : ℝ}
    (h0 : 0 ≤ ℓ) (hlX : ℓ < X) (hly : ℓ ≤ y) (hyX : y ≤ X) :
    G b r lam y ≤ G b r lam ℓ + (y - ℓ) * ((G b r lam X - G b r lam ℓ) / (X - ℓ)) := by
  have hne : X - ℓ ≠ 0 := ne_of_gt (sub_pos.2 hlX)
  set θ := (X - y) / (X - ℓ) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hp : 0 ≤ b * kf lam ℓ := mul_nonneg hb.le (kf_pos hl0 hl1 h0).le
  have hP : 0 ≤ b * kf lam X := mul_nonneg hb.le (kf_pos hl0 hl1 (by linarith)).le
  have key := (convexOn_rpow hr1).2 (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hP) hθ0
    (sub_nonneg.2 hθ1) (by ring : θ + (1 - θ) = 1)
  simp only [smul_eq_mul] at key
  have hpt : θ * (b * kf lam ℓ) + (1 - θ) * (b * kf lam X) = b * kf lam y := by
    rw [hθ]; unfold kf; field_simp; ring
  rw [hpt] at key
  have h1θ : (y - ℓ) * ((G b r lam X - G b r lam ℓ) / (X - ℓ))
      = (1 - θ) * (G b r lam X - G b r lam ℓ) := by
    rw [hθ]; field_simp; ring
  rw [h1θ]
  unfold G
  nlinarith [key]

variable {H : Type*} [Fintype H]

/-- A floor on every share caps each share. -/
theorem x_le_X [Nonempty H] {w : H → ℝ} (hpos : ∀ k, 0 < w k) {ℓ : ℝ}
    (hx : ∀ j, ℓ ≤ x w j) (i : H) : x w i ≤ 1 - mm H * ℓ := by
  have hN : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have hs : ∑ j, (x w j - ℓ) = 1 - (Fintype.card H : ℝ) * ℓ := by
    rw [Finset.sum_sub_distrib, HoldingsFeedback.shares_sum hN, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have h1 := Finset.single_le_sum (f := fun j => x w j - ℓ) (fun j _ => sub_nonneg.2 (hx j))
    (Finset.mem_univ i)
  unfold mm
  linarith

/-- (i) With every share at least `ℓ < 1/n`, total payouts are at most `G(1 − mℓ) + m G(ℓ)`. -/
theorem sum_bound [Nonempty H] (hb : 0 < b) (hr1 : 1 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {ℓ : ℝ} (h0 : 0 ≤ ℓ)
    (h1 : (Fintype.card H : ℝ) * ℓ < 1) (hx : ∀ j, ℓ ≤ x w j) :
    ∑ j, G b r lam (x w j) ≤ G b r lam (1 - mm H * ℓ) + mm H * G b r lam ℓ := by
  have hN : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have hXl : (1 - mm H * ℓ) - ℓ = 1 - (Fintype.card H : ℝ) * ℓ := by unfold mm; ring
  have hlX : ℓ < 1 - mm H * ℓ := by linarith
  have hne : (1 : ℝ) - (Fintype.card H : ℝ) * ℓ ≠ 0 := by linarith
  calc ∑ j, G b r lam (x w j)
      ≤ ∑ j, (G b r lam ℓ + (x w j - ℓ) *
          ((G b r lam (1 - mm H * ℓ) - G b r lam ℓ) / ((1 - mm H * ℓ) - ℓ))) :=
        Finset.sum_le_sum fun j _ =>
          chord hb hr1 hl0 hl1 h0 hlX (hx j) (x_le_X hpos hx j)
    _ = (Fintype.card H : ℝ) * G b r lam ℓ + (∑ j, x w j - (Fintype.card H : ℝ) * ℓ) *
          ((G b r lam (1 - mm H * ℓ) - G b r lam ℓ) / ((1 - mm H * ℓ) - ℓ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    _ = G b r lam (1 - mm H * ℓ) + mm H * G b r lam ℓ := by
        rw [HoldingsFeedback.shares_sum hN, hXl]
        field_simp
        unfold mm
        ring

/-! ### The dynamic -/

/-- The path. -/
def W (b r lam : ℝ) (u : H → ℝ) (t : ℕ) : H → ℝ := (gstep (fun k => (b * k) ^ r) lam)^[t] u

theorem W_succ (u : H → ℝ) (t : ℕ) :
    W b r lam u (t + 1) = gstep (fun k => (b * k) ^ r) lam (W b r lam u t) :=
  Function.iterate_succ_apply' _ _ _

theorem gstep_eq (w : H → ℝ) (i : H) :
    gstep (fun k => (b * k) ^ r) lam w i = w i + G b r lam (x w i) := rfl

theorem pos_W (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (t : ℕ) : ∀ k, 0 < W b r lam u t k := by
  induction t with
  | zero => exact hpos
  | succ t ih =>
    intro k
    rw [W_succ, gstep_eq]
    have := G_pos (r := r) hb hl0 hl1 (PowerCostFeedback.x_pos ih k).le
    linarith [ih k]

/-- (ii) A floor `ℓ` that holds from some date on rises to anything below `F(ℓ)`. -/
theorem lift [Nonempty H] (hb : 0 < b) (hr1 : 1 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 1 < Fintype.card H) {u : H → ℝ} (hpos : ∀ k, 0 < u k) {ℓ : ℝ} (h0 : 0 ≤ ℓ)
    (h1 : (Fintype.card H : ℝ) * ℓ < 1)
    (hev : ∀ᶠ t in atTop, ∀ i, ℓ ≤ x (W b r lam u t) i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ i, Fm b r lam (mm H) ℓ - δ ≤ x (W b r lam u t) i := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hr : 0 ≤ r := by linarith
  have hm : 0 ≤ mm H := by
    unfold mm
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast hn
    linarith
  set a := G b r lam ℓ with ha
  set M := G b r lam (1 - mm H * ℓ) + mm H * a with hM
  have ha0 : 0 < a := G_pos hb hl0 hl1 h0
  have hX0 : 0 ≤ 1 - mm H * ℓ := by unfold mm at *; nlinarith
  have hM0 : 0 < M := by
    have := G_pos (r := r) hb hl0 hl1 hX0
    have : 0 ≤ mm H * a := mul_nonneg hm ha0.le
    linarith
  set C := ∑ j, W b r lam u T j with hC
  have hC0 : 0 < C := Finset.sum_pos (fun j _ => pos_W hb hl0 hl1 hpos T j) Finset.univ_nonempty
  -- growth from date `T`
  have grow : ∀ s : ℕ, (∀ i, W b r lam u T i + s * a ≤ W b r lam u (T + s) i) ∧
      ∑ j, W b r lam u (T + s) j ≤ C + s * M := by
    intro s
    induction s with
    | zero => simp [hC]
    | succ s ih =>
      have hfl : ∀ i, ℓ ≤ x (W b r lam u (T + s)) i := hT (T + s) (Nat.le_add_right _ _)
      have hp := pos_W (r := r) hb hl0 hl1 hpos (T + s)
      rw [show T + (s + 1) = (T + s) + 1 from rfl, W_succ]
      refine ⟨fun i => ?_, ?_⟩
      · rw [gstep_eq]
        have := G_mono hb hr hl0 hl1 h0 (hfl i)
        have := ih.1 i
        push_cast
        linarith
      · simp only [gstep_eq]
        rw [Finset.sum_add_distrib]
        have := sum_bound hb hr1 hl0 hl1 hp h0 h1 hfl
        have := ih.2
        push_cast
        linarith
  obtain ⟨S, hS⟩ := exists_nat_gt (a * C / (M ^ 2 * δ))
  rw [eventually_atTop]
  refine ⟨T + S + 1, fun t ht i => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
  have hsS : (S : ℝ) + 1 ≤ s := by exact_mod_cast (show S + 1 ≤ s by omega)
  have hs0 : (0 : ℝ) < s := by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  obtain ⟨g1, g2⟩ := grow s
  have hp := pos_W (r := r) hb hl0 hl1 hpos (T + s)
  have hsum0 : 0 < ∑ j, W b r lam u (T + s) j :=
    Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty
  have hwi : s * a ≤ W b r lam u (T + s) i := by
    have := g1 i; have := pos_W (r := r) hb hl0 hl1 hpos T i; linarith
  have hlow : s * a / (C + s * M) ≤ x (W b r lam u (T + s)) i := by
    unfold x
    calc s * a / (C + s * M) ≤ s * a / ∑ j, W b r lam u (T + s) j := by
          gcongr
      _ ≤ W b r lam u (T + s) i / ∑ j, W b r lam u (T + s) j := by gcongr
  have hgap : a / M - s * a / (C + s * M) = a * C / (M * (C + s * M)) := by
    field_simp; ring
  have hsM : a * C < s * (M ^ 2 * δ) := by
    have := (div_lt_iff₀ (by positivity : 0 < M ^ 2 * δ)).1 hS
    nlinarith [mul_le_mul_of_nonneg_right (show (S : ℝ) ≤ s by linarith) (by positivity : (0 : ℝ) ≤ M ^ 2 * δ)]
  have hsmall : a * C / (M * (C + s * M)) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have e : δ * (M * (C + s * M)) = δ * M * C + s * (M ^ 2 * δ) := by ring
    have : 0 < δ * M * C := by positivity
    linarith
  have hF : Fm b r lam (mm H) ℓ = a / M := rfl
  rw [hF]
  linarith

/-- (iii) `F(ℓ) > ℓ` on `[0, 1/n)` is the one-leader condition `q(ρ)^r < ρ` at `ρ = (1 − mℓ)/ℓ`. -/
theorem lt_F (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1) {m : ℝ} (hm : 0 ≤ m)
    (hq : ∀ ρ, 1 < ρ → ((ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ)) ^ r < ρ) {ℓ : ℝ}
    (h0 : 0 ≤ ℓ) (h1 : (m + 1) * ℓ < 1) : ℓ < Fm b r lam m ℓ := by
  unfold Fm
  have hX0 : 0 ≤ 1 - m * ℓ := by nlinarith
  have hGX := G_pos (r := r) hb hl0 hl1 hX0
  have hGl := G_pos (r := r) hb hl0 hl1 h0
  have hden : 0 < G b r lam (1 - m * ℓ) + m * G b r lam ℓ := by
    have : 0 ≤ m * G b r lam ℓ := mul_nonneg hm hGl.le
    linarith
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact div_pos (G_pos hb hl0 hl1 le_rfl) (by rw [← h] at hden; exact hden)
  · set ρ := (1 - m * ℓ) / ℓ with hρ
    have hρℓ : ρ * ℓ = 1 - m * ℓ := div_mul_cancel₀ _ h.ne'
    have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ h]; linarith
    have hkl := kf_pos hl0 hl1 h0
    have hkX := kf_pos hl0 hl1 hX0
    have hd : 0 < 1 + lam * (m - 1) + lam * ρ := by nlinarith
    have hratio : kf lam (1 - m * ℓ) / kf lam ℓ
        = (ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ) := by
      rw [div_eq_div_iff hkl.ne' hd.ne']
      unfold kf
      linear_combination (lam - 1) * (lam * m + 1) * hρℓ
    have hG : G b r lam (1 - m * ℓ) / G b r lam ℓ
        = (kf lam (1 - m * ℓ) / kf lam ℓ) ^ r := by
      unfold G
      rw [Real.mul_rpow hb.le hkX.le, Real.mul_rpow hb.le hkl.le,
        mul_div_mul_left _ _ (Real.rpow_pos_of_pos hb r).ne', Real.div_rpow hkX.le hkl.le]
    have hlt : G b r lam (1 - m * ℓ) < ρ * G b r lam ℓ := by
      have := hq ρ hρ1
      rw [← hratio, ← hG, div_lt_iff₀ hGl] at this
      exact this
    rw [lt_div_iff₀ hden]
    have e : ℓ * (ρ * G b r lam ℓ) = (1 - m * ℓ) * G b r lam ℓ := by rw [← hρℓ]; ring
    have := mul_lt_mul_of_pos_left hlt h
    nlinarith

/-- (iv) Under the one-leader condition, every floor below `1/n` eventually holds. -/
theorem eventually_all [Nonempty H] (hb : 0 < b) (hr1 : 1 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 1 < Fintype.card H)
    (hq : ∀ ρ, 1 < ρ → ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r < ρ)
    {u : H → ℝ} (hpos : ∀ k, 0 < u k) {η : ℝ} (hη : η < 1 / Fintype.card H) :
    ∀ᶠ t in atTop, ∀ i, η ≤ x (W b r lam u t) i := by
  have hr : 0 ≤ r := by linarith
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ mm H := by
    unfold mm
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast hn
    linarith
  have hmN : mm H + 1 = (Fintype.card H : ℝ) := by unfold mm; ring
  let P : ℝ → Prop := fun ℓ => ∀ᶠ t in atTop, ∀ i, ℓ ≤ x (W b r lam u t) i
  have Pmono : ∀ {ℓ ℓ'}, ℓ' ≤ ℓ → P ℓ → P ℓ' := fun hl hP =>
    hP.mono fun t h i => le_trans hl (h i)
  have P0 : P 0 := Eventually.of_forall fun t i =>
    (PowerCostFeedback.x_pos (pos_W (r := r) hb hl0 hl1 hpos t) i).le
  set S : Set ℝ := {ℓ | 0 ≤ ℓ ∧ ℓ ≤ 1 / Fintype.card H ∧ P ℓ} with hSdef
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by positivity, P0⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := ⟨1 / Fintype.card H, fun ℓ h => h.2.1⟩
  set L := sSup S with hL
  have hL0 : 0 ≤ L := le_csSup hbdd h0S
  have hlarge : ¬ L < 1 / Fintype.card H := by
    intro hlt
    have hNL : (Fintype.card H : ℝ) * L < 1 := by
      rwa [lt_div_iff₀ hN, mul_comm] at hlt
    have hFL : L < Fm b r lam (mm H) L := lt_F hb hl0 hl1 hm hq hL0 (by rw [hmN]; exact hNL)
    have hcont : ContinuousAt (Fm b r lam (mm H)) L := by
      have hGc := G_continuous (b := b) (lam := lam) hr
      have hX0 : 0 ≤ 1 - mm H * L := by rw [← hmN] at hNL; nlinarith
      have hden : G b r lam (1 - mm H * L) + mm H * G b r lam L ≠ 0 := by
        have := G_pos (r := r) hb hl0 hl1 hX0
        have := mul_nonneg hm (G_pos (r := r) hb hl0 hl1 hL0).le
        linarith
      unfold Fm
      exact hGc.continuousAt.div
        ((hGc.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt.add
          (continuousAt_const.mul hGc.continuousAt)) hden
    set δ := (Fm b r lam (mm H) L - L) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hcont δ hδ0
    obtain ⟨ℓ', hℓ'S, hℓ'gt⟩ := exists_lt_of_lt_csSup hne (show L - ε < L by linarith)
    have hℓ'L : ℓ' ≤ L := le_csSup hbdd hℓ'S
    have hd : dist ℓ' L < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hF' := hball hd
    rw [Real.dist_eq, abs_lt] at hF'
    have hN' : (Fintype.card H : ℝ) * ℓ' < 1 := by
      have := mul_le_mul_of_nonneg_left hℓ'L hN.le; linarith
    have hP' := lift hb hr1 hl0 hl1 hn hpos hℓ'S.1 hN' hℓ'S.2.2 hδ0
    set c := min (Fm b r lam (mm H) ℓ' - δ) (1 / Fintype.card H) with hc
    have hcL : L < c := lt_min (by linarith [hF'.1]) hlt
    have hcS : c ∈ S := ⟨by linarith, min_le_right _ _, Pmono (min_le_left _ _) hP'⟩
    have := le_csSup hbdd hcS
    linarith
  obtain ⟨ℓ, hS, hgt⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hη (not_lt.1 hlarge))
  exact Pmono hgt.le hS.2.2

/-- (iv) Under the one-leader condition every share tends to `1/n`. -/
theorem squeeze_tendsto [Nonempty H] (hb : 0 < b) (hr1 : 1 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 1 < Fintype.card H)
    (hq : ∀ ρ, 1 < ρ → ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r < ρ)
    {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x (W b r lam u t) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hm : 0 < mm H := by
    unfold mm
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast hn
    linarith
  have e1 : mm H * (1 / Fintype.card H) = 1 - 1 / Fintype.card H := by
    unfold mm; field_simp
  rw [tendsto_order]
  constructor
  · intro a ha
    exact (eventually_all hb hr1 hl0 hl1 hn hq hpos
      (show (a + 1 / Fintype.card H) / 2 < 1 / Fintype.card H by linarith)).mono
      fun t h => by linarith [h i]
  · intro a ha
    have hη : 1 / (Fintype.card H : ℝ) - (a - 1 / Fintype.card H) / (2 * mm H)
        < 1 / Fintype.card H := by
      have : 0 < (a - 1 / Fintype.card H) / (2 * mm H) := div_pos (by linarith) (by positivity)
      linarith
    have e2 : mm H * ((a - 1 / Fintype.card H) / (2 * mm H)) = (a - 1 / Fintype.card H) / 2 := by
      field_simp
    refine (eventually_all hb hr1 hl0 hl1 hn hq hpos hη).mono fun t h => ?_
    have := x_le_X (pos_W (r := r) hb hl0 hl1 hpos t) h i
    have e3 : mm H * (1 / (Fintype.card H : ℝ) - (a - 1 / Fintype.card H) / (2 * mm H))
        = mm H * (1 / Fintype.card H) - mm H * ((a - 1 / Fintype.card H) / (2 * mm H)) := by ring
    rw [e3, e1, e2] at this
    linarith

/-- **The exact boundary.** For `n ≥ 2` households with power costs, every share tends to `1/n`
from every positive start if and only if `q(ρ)^r < ρ` for every `ρ > 1`. -/
theorem power_exact [Nonempty H] (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 1 < Fintype.card H) :
    (∀ u : H → ℝ, (∀ k, 0 < u k) → ∀ i : H,
      Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
        (𝓝 (1 / Fintype.card H))) ↔
    ∀ ρ, 1 < ρ → ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r < ρ := by
  constructor
  · intro h ρ hρ
    by_contra hc
    obtain ⟨u, hu, hnt⟩ := ManyTrap.not_equalise_of_trap hb hr hl0 hl1 hn
      (Classical.arbitrary H) hρ (not_lt.1 hc)
    exact hnt (h u hu _)
  · intro hq u hu i
    by_cases hr1 : 1 ≤ r
    · exact squeeze_tendsto hb hr1 hl0 hl1 hn hq hu i
    · exact ManyEqualisation.power_share_tendsto hb hr hl0 hl1 (by nlinarith) hu i

/-- The same condition in logarithms: for `ρ > 1`, `q(ρ)^r < ρ` iff `r < log ρ / log q(ρ)`. -/
theorem cond_iff_log {m : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 0 ≤ m) {ρ : ℝ} (hρ : 1 < ρ) :
    ((ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ)) ^ r < ρ ↔
      r < Real.log ρ / Real.log ((ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ)) := by
  have hd : 0 < 1 + lam * (m - 1) + lam * ρ := by nlinarith
  have hq1 : 1 < (ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ) := by
    rw [one_lt_div hd]; nlinarith
  have hq0 : 0 < (ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ) := by linarith
  rw [lt_div_iff₀ (Real.log_pos hq1), ← Real.log_rpow hq0,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 r) (by linarith)]

end ManyExact

end

#print axioms ManyExact.kf_pos
#print axioms ManyExact.G_pos
#print axioms ManyExact.G_mono
#print axioms ManyExact.G_continuous
#print axioms ManyExact.chord
#print axioms ManyExact.x_le_X
#print axioms ManyExact.sum_bound
#print axioms ManyExact.W_succ
#print axioms ManyExact.gstep_eq
#print axioms ManyExact.pos_W
#print axioms ManyExact.lift
#print axioms ManyExact.lt_F
#print axioms ManyExact.eventually_all
#print axioms ManyExact.squeeze_tendsto
#print axioms ManyExact.power_exact
#print axioms ManyExact.cond_iff_log
