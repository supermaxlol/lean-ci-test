import IncomeFixedPoint
import EffortFixedPoint

/-! Stage 834: several funds, contributions chosen jointly, returns fulfilled in every fund at once.

827 has one fund. Here there are finitely many funds `f ∈ F`. Household `h` has wealth `w_h > 0` now and, later,
other income `y_hf > 0` in each fund's payout good (for example the output of the enterprise fund `f` finances).
It splits its savings across funds at returns `R_f ≥ 1`, with utility

  `log (w_h − Σ_f τ_f) + Σ_f δ_hf log (y_hf + R_f τ_f)`.

The choice across funds is joint: what goes into one fund is not consumed and not available to the others.

(i)   `tau_opt`: under the interior condition `(1 + Δ_h) y_hf < δ_hf w_h` (`Δ_h = Σ_f δ_hf`) and `R ≥ 1`, the best
      split is `τ_hf(R) = δ_hf (w_h − T_h(R)) − y_hf / R_f` with total `T_h(R) = (Δ_h w_h − Σ_f y_hf / R_f)/(1 + Δ_h)`;
      every contribution is positive and no other feasible split is better.
(ii)  `cross`: a higher return in fund `g` raises the household's total saving and lowers what it puts in every
      other fund (the funds compete for savings).
(iii) `multi_fund`: given each fund's net productive inflow `n_f ≥ 0`, there are returns `R*` with
      `(R*_f − 1) S_f(R*) = n_f` in every fund simultaneously, where `S_f(R) = Σ_h τ_hf(R)`; so `R*_f S_f = S_f + n_f`:
      each fund pays out exactly its contributions plus its inflow, and every household's split is optimal at `R*`.
      Each `R*_f` lies in `[1, 1 + n_f / m_f]` with `m_f = Σ_h (δ_hf w_h /(1+Δ_h) − y_hf) > 0`. Brouwer (via 704
      `effort_fixed`).

Not claimed: uniqueness of `R*`; corner solutions (a household that would put nothing in some fund); the inflows `n_f`
are inputs here (832 derives one fund's inflow). -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace MultiFund

variable {F : Type*} [Fintype F]

/-- Total saving at returns `R`. -/
def tot (δ y : F → ℝ) (w : ℝ) (R : F → ℝ) : ℝ := ((∑ f, δ f) * w - ∑ f, y f / R f) / (1 + ∑ f, δ f)

/-- Contribution to fund `f`. -/
def tau (δ y : F → ℝ) (w : ℝ) (R : F → ℝ) (f : F) : ℝ := δ f * (w - tot δ y w R) - y f / R f

/-- Utility of a split `τ`. -/
def U (δ y : F → ℝ) (w : ℝ) (R τ : F → ℝ) : ℝ :=
  Real.log (w - ∑ f, τ f) + ∑ f, δ f * Real.log (y f + R f * τ f)

theorem w_sub_tot {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (w : ℝ) (R : F → ℝ) :
    w - tot δ y w R = (w + ∑ f, y f / R f) / (1 + ∑ f, δ f) := by
  have : 0 < 1 + ∑ f, δ f := by have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  unfold tot; field_simp; ring

theorem w_sub_tot_ge {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) {w : ℝ} {R : F → ℝ}
    (hR : ∀ f, 0 < R f) : w / (1 + ∑ f, δ f) ≤ w - tot δ y w R := by
  have hD : 0 < 1 + ∑ f, δ f := by have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  rw [w_sub_tot hδ]
  apply div_le_div_of_nonneg_right _ hD.le
  have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (div_pos (hy f) (hR f)).le)
  linarith

theorem sum_tau {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (w : ℝ) (R : F → ℝ) :
    ∑ f, tau δ y w R f = tot δ y w R := by
  have hD : 0 < 1 + ∑ f, δ f := by have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  unfold tau
  rw [sum_sub_distrib, ← sum_mul]
  unfold tot; field_simp; ring

theorem key {δ y : F → ℝ} (w : ℝ) {R : F → ℝ} (hR : ∀ f, 0 < R f) (f : F) :
    y f + R f * tau δ y w R f = R f * (δ f * (w - tot δ y w R)) := by
  unfold tau; have := (hR f).ne'; field_simp; ring

/-- Every contribution is at least `δ_f w/(1+Δ) − y_f`, hence positive under the interior condition. -/
theorem tau_ge {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) {w : ℝ} {R : F → ℝ}
    (hR : ∀ f, 1 ≤ R f) (f : F) : δ f * w / (1 + ∑ g, δ g) - y f ≤ tau δ y w R f := by
  have hR0 : ∀ g, 0 < R g := fun g => lt_of_lt_of_le one_pos (hR g)
  have h1 := mul_le_mul_of_nonneg_left (w_sub_tot_ge (w := w) (R := R) hδ hy hR0) (hδ f).le
  have h2 : y f / R f ≤ y f := div_le_self (hy f).le (hR f)
  unfold tau
  rw [mul_div_assoc]
  linarith

/-- (i) The split is optimal. -/
theorem tau_opt {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) {w : ℝ} (hw : 0 < w) {R : F → ℝ}
    (hR : ∀ f, 1 ≤ R f) {τ : F → ℝ} (hτ0 : ∀ f, 0 ≤ τ f) (hτw : ∑ f, τ f < w) :
    U δ y w R τ ≤ U δ y w R (tau δ y w R) := by
  have hR0 : ∀ g, 0 < R g := fun g => lt_of_lt_of_le one_pos (hR g)
  have hD : 0 < 1 + ∑ f, δ f := by have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  set T := tot δ y w R with hT
  have hA : 0 < w - T := lt_of_lt_of_le (div_pos hw hD) (w_sub_tot_ge hδ hy hR0)
  have hA' : 0 < w - ∑ f, τ f := by linarith
  have hB : ∀ f, 0 < y f + R f * tau δ y w R f := fun f => by
    rw [key w hR0 f]; exact mul_pos (hR0 f) (mul_pos (hδ f) hA)
  have hB' : ∀ f, 0 < y f + R f * τ f := fun f => by nlinarith [hy f, hR0 f, hτ0 f]
  -- first term
  have l1 := Real.log_le_sub_one_of_pos (div_pos hA' hA)
  rw [Real.log_div hA'.ne' hA.ne'] at l1
  -- fund terms
  have l2 : ∀ f, δ f * Real.log (y f + R f * τ f) - δ f * Real.log (y f + R f * tau δ y w R f)
      ≤ (τ f - tau δ y w R f) / (w - T) := by
    intro f
    have l := Real.log_le_sub_one_of_pos (div_pos (hB' f) (hB f))
    rw [Real.log_div (hB' f).ne' (hB f).ne'] at l
    have e : δ f * ((y f + R f * τ f) / (y f + R f * tau δ y w R f) - 1) = (τ f - tau δ y w R f) / (w - T) := by
      have kf := key (δ := δ) (y := y) w hR0 f
      rw [← hT] at kf
      have hRf := (hR0 f).ne'; have hδf := (hδ f).ne'; have hAT := hA.ne'
      have hnum : y f + R f * τ f = R f * (δ f * (w - T)) + R f * (τ f - tau δ y w R f) := by
        linear_combination kf
      rw [kf, hnum]
      field_simp
      ring
    rw [← mul_sub, ← e]
    exact mul_le_mul_of_nonneg_left l (hδ f).le
  have hs := sum_le_sum (fun f (_ : f ∈ Finset.univ) => l2 f)
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_tau hδ] at hs
  unfold U
  rw [sum_tau hδ]
  have e1 : (w - ∑ f, τ f) / (w - T) - 1 = (T - ∑ f, τ f) / (w - T) := by field_simp; ring
  rw [e1] at l1
  have e2 : (T - ∑ f, τ f) / (w - T) + ((∑ f, τ f) - T) / (w - T) = 0 := by field_simp; ring
  linarith

/-- (ii) Competition between funds: a higher return in `g` lowers the contribution to every other fund. -/
theorem cross {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) (w : ℝ) {R R' : F → ℝ}
    (hR : ∀ f, 0 < R f) (hle : R ≤ R') (f : F) (hf : R' f = R f) :
    tot δ y w R ≤ tot δ y w R' ∧ tau δ y w R' f ≤ tau δ y w R f := by
  have hD : 0 < 1 + ∑ f, δ f := by have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  have hs : ∑ g, y g / R' g ≤ ∑ g, y g / R g :=
    sum_le_sum (fun g _ => div_le_div_of_nonneg_left (hy g).le (hR g) (hle g))
  have ht : tot δ y w R ≤ tot δ y w R' := by
    unfold tot; apply div_le_div_of_nonneg_right _ hD.le; linarith
  refine ⟨ht, ?_⟩
  unfold tau; rw [hf]
  have := mul_le_mul_of_nonneg_left ht (hδ f).le
  linarith

variable {H : Type*} [Fintype H] [Nonempty H]

/-- Contributions to fund `f`. -/
def Sf (δ y : H → F → ℝ) (w : H → ℝ) (R : F → ℝ) (f : F) : ℝ := ∑ h, tau (δ h) (y h) (w h) R f

/-- The lower bound on a fund's contributions. -/
def m (δ y : H → F → ℝ) (w : H → ℝ) (f : F) : ℝ := ∑ h, (δ h f * w h / (1 + ∑ g, δ h g) - y h f)

theorem tau_cont {δ y : F → ℝ} (w : ℝ) (f : F) :
    ContinuousOn (fun R : F → ℝ => tau δ y w R f) {R | ∀ g, 0 < R g} := by
  unfold tau tot
  have hq : ∀ g, ContinuousOn (fun R : F → ℝ => y g / R g) {R | ∀ g, 0 < R g} := fun g =>
    continuousOn_const.div (continuous_apply g).continuousOn (fun R hR => (hR g).ne')
  have hsum : ContinuousOn (fun R : F → ℝ => ∑ g, y g / R g) {R | ∀ g, 0 < R g} :=
    continuousOn_finsetSum _ (fun g _ => hq g)
  exact (continuousOn_const.mul (continuousOn_const.sub
    ((continuousOn_const.sub hsum).div_const _))).sub (hq f)

/-- (iii) Returns fulfilled in every fund at once. -/
theorem multi_fund {δ y : H → F → ℝ} {w : H → ℝ} (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    (hw : ∀ h, 0 < w h) (hint : ∀ h f, (1 + ∑ g, δ h g) * y h f < δ h f * w h)
    {n : F → ℝ} (hn : ∀ f, 0 ≤ n f) :
    (∀ f, 0 < m δ y w f) ∧
    ∃ R : F → ℝ, (∀ f, 1 ≤ R f ∧ R f ≤ 1 + n f / m δ y w f) ∧
      (∀ f, (R f - 1) * Sf δ y w R f = n f) ∧
      (∀ f, R f * Sf δ y w R f = Sf δ y w R f + n f) ∧
      (∀ h f, 0 < tau (δ h) (y h) (w h) R f) ∧
      (∀ h τ, (∀ f, 0 ≤ τ f) → ∑ f, τ f < w h →
        U (δ h) (y h) (w h) R τ ≤ U (δ h) (y h) (w h) R (tau (δ h) (y h) (w h) R)) := by
  have hDh : ∀ h, 0 < 1 + ∑ g, δ h g := fun h => by
    have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ h f).le); linarith
  have hpos : ∀ h f, 0 < δ h f * w h / (1 + ∑ g, δ h g) - y h f := fun h f => by
    rw [sub_pos, lt_div_iff₀ (hDh h)]; linarith [hint h f]
  have hm : ∀ f, 0 < m δ y w f := fun f =>
    sum_pos (fun h _ => hpos h f) univ_nonempty
  have hSm : ∀ R : F → ℝ, (∀ f, 1 ≤ R f) → ∀ f, m δ y w f ≤ Sf δ y w R f := fun R hR f =>
    sum_le_sum (fun h _ => tau_ge (hδ h) (hy h) hR f)
  set lo : F → ℝ := fun _ => 1
  set hi : F → ℝ := fun f => 1 + n f / m δ y w f
  have hlh : lo ≤ hi := fun f => by
    show (1 : ℝ) ≤ 1 + n f / m δ y w f; have := div_nonneg (hn f) (hm f).le; linarith
  let Φ : (F → ℝ) → (F → ℝ) := fun R f => 1 + n f / Sf δ y w R f
  have hbox : ∀ R ∈ Icc lo hi, ∀ f, 1 ≤ R f := fun R hR f => hR.1 f
  have hc : ContinuousOn Φ (Icc lo hi) := by
    apply continuousOn_pi.2
    intro f
    have hsub : Icc lo hi ⊆ {R | ∀ g, 0 < R g} := fun R hR g => lt_of_lt_of_le one_pos (hR.1 g)
    have hS : ContinuousOn (fun R => Sf δ y w R f) (Icc lo hi) :=
      continuousOn_finsetSum _ (fun h _ => (tau_cont (w h) f).mono hsub)
    exact continuousOn_const.add (continuousOn_const.div hS
      (fun R hR => ((hm f).trans_le (hSm R (hbox R hR) f)).ne'))
  have hmap : ∀ R ∈ Icc lo hi, Φ R ∈ Icc lo hi := by
    intro R hR
    refine ⟨fun f => ?_, fun f => ?_⟩
    · show (1 : ℝ) ≤ 1 + n f / Sf δ y w R f
      have := div_nonneg (hn f) ((hm f).trans_le (hSm R (hbox R hR) f)).le; linarith
    · show 1 + n f / Sf δ y w R f ≤ 1 + n f / m δ y w f
      have := div_le_div_of_nonneg_left (hn f) (hm f) (hSm R (hbox R hR) f); linarith
  obtain ⟨R, hRb, hRfix⟩ := EffortFixedPoint.effort_fixed hlh hc hmap
  have hR1 := hbox R hRb
  have hSpos : ∀ f, 0 < Sf δ y w R f := fun f => (hm f).trans_le (hSm R hR1 f)
  have hfix : ∀ f, (R f - 1) * Sf δ y w R f = n f := fun f => by
    have e : 1 + n f / Sf δ y w R f = R f := congrFun hRfix f
    have := (hSpos f).ne'
    rw [← e]; field_simp; ring
  refine ⟨hm, R, fun f => ⟨hR1 f, hRb.2 f⟩, hfix, fun f => by linarith [hfix f], fun h f => ?_,
    fun h τ h0 hs => tau_opt (hδ h) (hy h) (hw h) hR1 h0 hs⟩
  exact (hpos h f).trans_le (tau_ge (hδ h) (hy h) hR1 f)

#print axioms MultiFund.w_sub_tot
#print axioms MultiFund.w_sub_tot_ge
#print axioms MultiFund.sum_tau
#print axioms MultiFund.key
#print axioms MultiFund.tau_ge
#print axioms MultiFund.tau_opt
#print axioms MultiFund.cross
#print axioms MultiFund.tau_cont
#print axioms MultiFund.multi_fund

end MultiFund
