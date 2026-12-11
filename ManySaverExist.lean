/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: a stationary split exists (Stage 968)

Setting of Stage 967: `n` households with saving fractions `κ_i > 0`, issuance `γ > 0`, and the
part `1 - λ > 0` of new shares spread equally.

* `den_mono`: each `den_i(M)` rises with the saving mass `M`.
* `F_low`: at `M = κ_max` every share is at most `1/n`, so `F(κ_max) ≤ 1`.
* `exists_fixed`: some split on the simplex is stationary. The proof finds a mass `M` with
  `F(M) = 1` by the intermediate value theorem on `[M₁, κ_max]`, where
  `M₁ = (1 + λγ) κ_max / (1 + γ - (1-λ)γ/n)` makes the most frugal saver's share exactly `1`.

**Not claimed here.** Uniqueness is Stage 969. Convergence of the `n`-saver path from any start
is not proved for `n > 2`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverExist
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem den_mono (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hκ : ∀ i, 0 < κ i)
    (M M' : ℝ) (hM : 0 < M) (hMM : M ≤ M') (i : I) : den γ lam κ M i ≤ den γ lam κ M' i := by
  unfold den
  have ha : 0 ≤ (1 + lam * γ) * κ i :=
    mul_nonneg (by have := mul_nonneg hl0 hγ; linarith) (hκ i).le
  have := div_le_div_of_nonneg_left ha hM hMM
  linarith

theorem F_low [Nonempty I] (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (imax : I) (hmax : ∀ i, κ i ≤ κ imax) :
    F γ lam κ (κ imax) ≤ 1 := by
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hn := card_pos_real (I := I)
  have ha : 0 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  have hK := hκ imax
  have hnc : cc I γ lam * (Fintype.card I : ℝ) = (1 - lam) * γ := by
    have := hn.ne'
    unfold cc; field_simp
  have hpos : 0 < (1 - lam) * γ := mul_pos (by linarith) hγ
  have each : ∀ i, share γ lam κ (κ imax) i ≤ 1 / (Fintype.card I : ℝ) := by
    intro i
    have hq : (1 + lam * γ) * κ i / κ imax ≤ 1 + lam * γ := by
      rw [div_le_iff₀ hK]; exact mul_le_mul_of_nonneg_left (hmax i) ha
    have hd : (1 - lam) * γ ≤ den γ lam κ (κ imax) i := by unfold den; linarith
    have hd0 : 0 < den γ lam κ (κ imax) i := lt_of_lt_of_le hpos hd
    unfold share
    rw [div_le_div_iff₀ hd0 hn]
    linarith
  calc F γ lam κ (κ imax) ≤ ∑ _i : I, 1 / (Fintype.card I : ℝ) :=
        sum_le_sum (fun i _ => each i)
    _ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hn.ne'

theorem exists_fixed [Nonempty I] (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃ s : I → ℝ, Simplex s ∧ stepK γ lam κ s = s := by
  obtain ⟨imax, -, hmax'⟩ := exists_max_image univ κ univ_nonempty
  have hmax : ∀ i, κ i ≤ κ imax := fun i => hmax' i (mem_univ i)
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hn := card_pos_real (I := I)
  have hn1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  have hK := hκ imax
  have hpos : 0 ≤ (1 - lam) * γ := (mul_pos (by linarith) hγ).le
  have hcb : cc I γ lam ≤ (1 - lam) * γ := by
    show (1 - lam) * γ / (Fintype.card I : ℝ) ≤ _
    rw [div_le_iff₀ hn]; nlinarith
  have hbc : 0 < 1 + γ - cc I γ lam := by nlinarith
  set M1 := (1 + lam * γ) * κ imax / (1 + γ - cc I γ lam) with hM1
  have hM1pos : 0 < M1 := div_pos (mul_pos ha hK) hbc
  have hM12 : M1 ≤ κ imax := by
    rw [hM1, div_le_iff₀ hbc]
    nlinarith [mul_nonneg hK.le (sub_nonneg.2 hcb)]
  have hden1 : den γ lam κ M1 imax = cc I γ lam := by
    have h1 := (mul_pos ha hK).ne'
    have h2 := hbc.ne'
    unfold den; rw [hM1]; field_simp; ring
  have hdenpos : ∀ x ∈ Set.Icc M1 (κ imax), ∀ i, 0 < den γ lam κ x i := by
    intro x hx i
    have e1 : den γ lam κ M1 imax ≤ den γ lam κ M1 i := by
      unfold den
      have : (1 + lam * γ) * κ i / M1 ≤ (1 + lam * γ) * κ imax / M1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax i) ha.le) hM1pos.le
      linarith
    have e2 := den_mono γ lam κ hγ.le hl0 hκ M1 x hM1pos hx.1 i
    linarith
  have hF1 : 1 ≤ F γ lam κ M1 := by
    have h := single_le_sum (f := fun i => share γ lam κ M1 i)
      (fun i _ => div_nonneg hc.le (hdenpos M1 ⟨le_rfl, hM12⟩ i).le) (mem_univ imax)
    have e : share γ lam κ M1 imax = 1 := by
      unfold share; rw [hden1]; exact div_self hc.ne'
    rw [e] at h
    exact h
  have hF2 := F_low γ lam κ hγ hl0 hl1 hκ imax hmax
  have hcont : ContinuousOn (F γ lam κ) (Set.Icc M1 (κ imax)) := by
    unfold F share den
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.div
    · exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
        (fun x hx => (lt_of_lt_of_le hM1pos hx.1).ne'))
    · intro x hx; exact (hdenpos x hx i).ne'
  obtain ⟨M, hM, hFM⟩ := intermediate_value_Icc' hM12 hcont ⟨hF2, hF1⟩
  obtain ⟨hs, -, hfix⟩ := of_form γ lam κ hγ hl0 hl1 M (lt_of_lt_of_le hM1pos hM.1)
    (fun i => hdenpos M hM i) hFM
  exact ⟨share γ lam κ M, hs, hfix⟩

end ManySaverExist

#print axioms ManySaverExist.den_mono
#print axioms ManySaverExist.F_low
#print axioms ManySaverExist.exists_fixed
