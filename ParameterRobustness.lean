/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CertifiedAlgorithms
import ShockSharing

/-!
# Robustness to parameter uncertainty (Stage 1093)

In the productive network of Stage 1070, fix the productivity witness `xb > 0` with
`A xb < xb` and its slack `d = xb - A xb > 0`.

* `output_upper_robust`: if demand rises by at most `ε d`, gross output rises by at most `ε xb`.
* `output_lower_robust`: if demand falls by at most `ε d`, gross output falls by at most `ε xb`.
* `output_robust`: together, demand within `ε d` of `c` keeps output within `ε xb` of the
  equilibrium output, in every good. The bound is linear in `ε`.

**Built on earlier stages.** The certificates of Stage 1090. Under ownership a loss short of total
value leaves both sides with something (Stage 361, `equity_survives_361`), while under debt a loss
at least the equity wipes the entrepreneur out (`debt_wipeout_361`).

**Not claimed here.** Robustness to changes in the technology `A` itself beyond Stage 1078's
monotonicity.
-/

noncomputable section
open scoped BigOperators

namespace ParameterRobustness

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem mulVec_add_smul (A : G → G → ℝ) (x y : G → ℝ) (e : ℝ) (g : G) :
    mulVec A (fun h => x h + e * y h) g = mulVec A x g + e * mulVec A y g := by
  unfold mulVec
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem output_upper_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, c' g ≤ c g + e * (xb g - mulVec A xb g))
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x' g ≤ x g + e * xb g :=
  CertifiedAlgorithms.upper_certificate hA hP hx' (up := fun h => x h + e * xb h) (fun h => by
    rw [mulVec_add_smul]; have := hc h; have := hx h; nlinarith) g

theorem output_lower_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, c g - e * (xb g - mulVec A xb g) ≤ c' g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x g - e * xb g ≤ x' g := by
  have := CertifiedAlgorithms.lower_certificate hA hP hx' (lo := fun h => x h + (-e) * xb h)
    (fun h => by rw [mulVec_add_smul]; have := hc h; have := hx h; nlinarith) g
  linarith

theorem output_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, |c' g - c g| ≤ e * (xb g - mulVec A xb g))
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    |x' g - x g| ≤ e * xb g := by
  rw [abs_le]
  have h1 := output_upper_robust hA hP (xb := xb) (e := e) (fun h => by linarith [(abs_le.mp (hc h)).2]) hx hx' g
  have h2 := output_lower_robust hA hP (xb := xb) (e := e) (fun h => by linarith [(abs_le.mp (hc h)).1]) hx hx' g
  constructor <;> linarith

alias equity_survives_361 := ShockSharing.equity_survives
alias debt_wipeout_361 := ShockSharing.debt_wipeout

end ParameterRobustness

#print axioms ParameterRobustness.mulVec_add_smul
#print axioms ParameterRobustness.output_upper_robust
#print axioms ParameterRobustness.output_lower_robust
#print axioms ParameterRobustness.output_robust
