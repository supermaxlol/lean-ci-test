import MarkovLimit

/-! Stage 743 (draft): the persistent-Markov value coefficient WITHOUT Blackwell discounting (741's open case).

741 needed Blackwell discounting `M_e(B + c) ≤ M_e(B) + ahi·c`, which holds for power-mean certainty equivalents
with exponent `≥ 1` but can fail below 1. Here only two properties are used, both true for every power mean (any
exponent) and for every Epstein–Zin certainty equivalent (677 `EZHorizonHist.Mt_hom` is the same homogeneity):
`M_e` is monotone and positively homogeneous of degree 1, plus 733's bound `M_e(c) ≤ ahi·c`, `ahi < 1`.
(i)   `fixed_le` / `fixed_unique`: any two nonnegative solutions of `B(e) = 1 + M_e(B)` coincide. Ratio argument
      (as 394/608): if `t = max_e B/B' > 1` then `B ≤ t·B'` gives `B(e₀) ≤ t·B'(e₀) − (t − 1) < B(e₀)`.
(ii)  `Bm_mono`: the root coefficients `B_n` (733) increase in `n`.
(iii) `coeff_limit_hom`: `B_n` converges to a solution `B*` (monotone and bounded by `1/(1 − ahi)`; the limit is a
      fixed point by a squeeze using homogeneity: `B* ≤ (1+ε)·B_n` eventually, so `M(B*) ≤ (1+ε)(B* − 1)`), and it
      is the unique nonnegative solution.
Not claimed: a closed form (none expected; one nonlinear equation per state).
Status: PROVED (REPL-clean 2026-12-01). -/
noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace MarkovHom
open MarkovCoeff

variable {E : Type*} [Fintype E]

section
variable {M : E → (E → ℝ) → ℝ} (hM : ∀ e (f g : E → ℝ), f ≤ g → M e f ≤ M e g)
  (hH : ∀ e (f : E → ℝ) (c : ℝ), 0 ≤ c → M e (fun x => c * f x) = c * M e f)
include hM hH

omit [Fintype E] hM in
lemma M_zero (e : E) : M e (fun _ => 0) = 0 := by
  have := hH e (fun _ => 0) 0 le_rfl
  simpa using this

omit [Fintype E] in
lemma M_nonneg (e : E) {f : E → ℝ} (hf : 0 ≤ f) : 0 ≤ M e f := by
  have := hM e (fun _ => 0) f hf
  rwa [M_zero hH] at this

/-- (i) Comparison of nonnegative fixed points. -/
theorem fixed_le {B B' : E → ℝ} (hB : ∀ e, B e = 1 + M e B) (hB' : ∀ e, B' e = 1 + M e B')
    (h0' : 0 ≤ B') (e : E) : B e ≤ B' e := by
  have hpos : ∀ x, 0 < B' x := fun x => by
    rw [hB' x]; linarith [M_nonneg hM hH x h0']
  have : Nonempty E := ⟨e⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max fun x => B x / B' x
  set t := B e0 / B' e0 with ht
  by_contra hlt
  push Not at hlt
  have ht1 : 1 < t := by
    have := he0 e
    exact lt_of_lt_of_le ((one_lt_div (hpos e)).2 hlt) this
  have hle : B ≤ fun x => t * B' x := fun x => by
    have := he0 x
    rw [div_le_iff₀ (hpos x)] at this
    exact this
  have h1 := hM e0 _ _ hle
  rw [hH e0 B' t (by linarith)] at h1
  have htB : t * B' e0 = B e0 := by rw [ht]; exact div_mul_cancel₀ _ (hpos e0).ne'
  have h2 : B e0 ≤ 1 + t * (B' e0 - 1) := by
    rw [hB e0]; have := hB' e0; nlinarith
  nlinarith

theorem fixed_unique {B B' : E → ℝ} (hB : ∀ e, B e = 1 + M e B) (hB' : ∀ e, B' e = 1 + M e B')
    (h0 : 0 ≤ B) (h0' : 0 ≤ B') : B = B' :=
  funext fun e => le_antisymm (fixed_le hM hH hB hB' h0' e) (fixed_le hM hH hB' hB h0 e)

omit [Fintype E] in
/-- (ii) The root coefficients increase. -/
lemma Bm_mono : ∀ n e, Bm M n e ≤ Bm M (n + 1) e := by
  intro n
  induction n with
  | zero =>
    intro e
    have h1 : (0 : ℝ) ≤ M e (fun _ => 1) := M_nonneg hM hH e (fun _ => zero_le_one)
    show (1 : ℝ) ≤ 1 + M e (fun _ => 1)
    linarith
  | succ n ih =>
    intro e
    show 1 + M e (Bm M n) ≤ 1 + M e (Bm M (n + 1))
    linarith [hM e _ _ ih]

/-- (iii) The limit coefficient exists, solves the equation, and is the unique nonnegative solution. -/
theorem coeff_limit_hom {ahi : ℝ} (h0 : 0 ≤ ahi) (h1 : ahi < 1)
    (hhi : ∀ e c, 0 ≤ c → M e (fun _ => c) ≤ ahi * c) :
    ∃ Bs : E → ℝ, (∀ e, Bs e = 1 + M e Bs) ∧ 0 ≤ Bs ∧
      (∀ W : E → ℝ, (∀ e, W e = 1 + M e W) → 0 ≤ W → W = Bs) ∧
      Tendsto (fun n => Bm M n) atTop (𝓝 Bs) := by
  have hlo0 : ∀ e c, 0 ≤ c → 0 * c ≤ M e (fun _ => c) := fun e c hc => by
    rw [zero_mul]; exact M_nonneg hM hH e (fun _ => hc)
  have hb := Bm_bounds hM le_rfl h0 hlo0 hhi
  have hup : ∀ n e, Bm M n e ≤ (1 - ahi)⁻¹ := fun n e => by
    refine (hb n e).2.trans ?_
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) h0 h1
    rw [← Finset.range_eq_Ico, pow_zero] at this
    simpa [one_div] using this
  have hmono : ∀ e, Monotone fun n => Bm M n e := fun e =>
    monotone_nat_of_le_succ fun n => Bm_mono hM hH n e
  have hbdd : ∀ e, BddAbove (Set.range fun n => Bm M n e) := fun e =>
    ⟨(1 - ahi)⁻¹, by rintro _ ⟨n, rfl⟩; exact hup n e⟩
  set L : E → ℝ := fun e => ⨆ n, Bm M n e with hL
  have hlim : ∀ e, Tendsto (fun n => Bm M n e) atTop (𝓝 (L e)) := fun e =>
    tendsto_atTop_ciSup (hmono e) (hbdd e)
  have hBL : ∀ n e, Bm M n e ≤ L e := fun n e => le_ciSup (hbdd e) n
  have hL1 : ∀ e, 1 ≤ L e := fun e => hBL 0 e
  have hL0 : 0 ≤ L := fun e => zero_le_one.trans (hL1 e)
  have hfix : ∀ e, L e = 1 + M e L := by
    intro e
    apply le_antisymm
    · -- every iterate is below `1 + M L`
      refine ciSup_le fun n => ?_
      cases n with
      | zero => show (1 : ℝ) ≤ 1 + M e L; linarith [M_nonneg hM hH e hL0]
      | succ n =>
        show 1 + M e (Bm M n) ≤ 1 + M e L
        linarith [hM e _ _ fun x => hBL n x]
    · -- squeeze with homogeneity
      have key : ∀ ε, 0 < ε → M e L ≤ (1 + ε) * (L e - 1) := by
        intro ε hε
        have hev : ∀ᶠ n in atTop, ∀ x, L x / (1 + ε) < Bm M n x := by
          refine Filter.eventually_all.2 fun x => (tendsto_order.1 (hlim x)).1 _ ?_
          rw [div_lt_iff₀ (by linarith)]; nlinarith [hL1 x]
        obtain ⟨n, hn⟩ := hev.exists
        have hle : L ≤ fun x => (1 + ε) * Bm M n x := fun x => by
          have := hn x; rw [div_lt_iff₀ (by linarith)] at this; linarith
        have a1 := hM e _ _ hle
        rw [hH e _ _ (by linarith)] at a1
        have a2 : M e (Bm M n) = Bm M (n + 1) e - 1 := by show _ = 1 + M e (Bm M n) - 1; ring
        rw [a2] at a1
        have a3 := hBL (n + 1) e
        nlinarith
      have hLe : 0 < L e := lt_of_lt_of_le one_pos (hL1 e)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := key (δ / L e) (div_pos hδ hLe)
      have a4 : δ / L e * (L e - 1) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hLe]; nlinarith [hL1 e]
      nlinarith
  refine ⟨L, hfix, hL0, fun W hW hW0 => fixed_unique hM hH hW hfix hW0 hL0, tendsto_pi_nhds.2 hlim⟩

end

end MarkovHom

end

#print axioms MarkovHom.fixed_unique
#print axioms MarkovHom.coeff_limit_hom
