/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductionHolder
import WageGrant

/-!
# A more patient holder raises everyone's wage (Stage 932)

In the stationary state of Stages 917 and 921 the capital stock is set by the patience `b` of the
most patient household. This stage compares two economies that differ only in `b`.

* `kstar_mono`: a more patient top household means a strictly larger capital stock `K*`.
* `wage_mono`: the wage `(1 - α) A K^α` rises strictly with `K`.
* `spillover`: so every non-holder's consumption, its wage share `w(K*) / n`, is strictly higher
  when the holder is more patient.
* `return_falls`: and the gross return `R* = 1 / b` is strictly lower.

So concentration of capital in the most patient household is not a loss for the others in this
model: the more patient that household is, the more capital there is and the higher the wage.

**Not claimed here.** A welfare ranking across economies for the holder itself, or for
households with different patience.
-/

noncomputable section

namespace PatienceSpillover
open ModifiedGoldenRule ProductionHolder WageGrant

theorem kstar_mono (α A b1 b2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (h1 : 0 < b1)
    (h12 : b1 < b2) (h2 : b2 < 1) : kstar α A b1 < kstar α A b2 := by
  have hd1 : 0 < 1 - b1 := by linarith
  have hd2 : 0 < 1 - b2 := by linarith
  have hαA : 0 < α * A := mul_pos hα hA
  have hn1 : 0 < α * A * b1 := mul_pos hαA h1
  have hn2 : 0 < α * A * b2 := mul_pos hαA (by linarith)
  have s1 : α * A * b1 / (1 - b1) < α * A * b2 / (1 - b1) :=
    (div_lt_div_iff_of_pos_right hd1).2 (mul_lt_mul_of_pos_left h12 hαA)
  have s2 : α * A * b2 / (1 - b1) < α * A * b2 / (1 - b2) :=
    div_lt_div_of_pos_left hn2 hd2 (by linarith)
  unfold kstar
  exact Real.rpow_lt_rpow (div_pos hn1 hd1).le (s1.trans s2) (div_pos one_pos (by linarith))

theorem wage_mono (α A K1 K2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK1 : 0 < K1)
    (h : K1 < K2) : wage α A K1 < wage α A K2 := by
  unfold wage
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK1.le h hα) (mul_pos (by linarith) hA)

theorem spillover (α A b1 b2 n : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (h1 : 0 < b1)
    (h12 : b1 < b2) (h2 : b2 < 1) (hn : 0 < n) :
    wage α A (kstar α A b1) / n < wage α A (kstar α A b2) / n :=
  (div_lt_div_iff_of_pos_right hn).2 (wage_mono α A _ _ hα hα1 hA
    (kstar_pos α A b1 hα hA h1 (by linarith)) (kstar_mono α A b1 b2 hα hα1 hA h1 h12 h2))

theorem return_falls (α A b1 b2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (h1 : 0 < b1)
    (h12 : b1 < b2) (h2 : b2 < 1) : rstar α A b2 < rstar α A b1 := by
  have e1 := rstar_patient α A b1 hα hα1 hA h1 (by linarith)
  have e2 := rstar_patient α A b2 hα hα1 hA (by linarith) h2
  have p1 := rstar_pos α A b1 hα hA h1 (by linarith)
  have p2 := rstar_pos α A b2 hα hA (by linarith) h2
  nlinarith

end PatienceSpillover

#print axioms PatienceSpillover.kstar_mono
#print axioms PatienceSpillover.wage_mono
#print axioms PatienceSpillover.spillover
#print axioms PatienceSpillover.return_falls
