/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourIncomeEffect
import DepreciationGolden

/-!
# The capital holder works less (Stage 958)

At the stationary state of Stage 922 the most patient household holds `K = K*_δ` and earns the net
capital income `m = (R - 1) K`, where `R = 1 - δ + α A K^(α-1)`. Let it choose hours as in Stage
953, at a wage rate `w > 0`, with the same taste for leisure `φ > 0` as a wage-only household.

* `holder_income_pos`: the holder's net capital income is positive.
* `holder_works_less`: the holder chooses strictly fewer hours than a wage-only household.
* `holder_idle`: if `w ≤ φ (R - 1) K`, the holder's best choice is not to work at all.

So once labour is chosen, ownership and labour separate: capital holders supply less labour, and
with a low enough wage, none.

**Not claimed here.** The joint fixed point in which the holder's hours feed back into output,
wages and the stationary stock. That is open.
-/

noncomputable section

namespace HolderLabour
open LabourChoice LabourIncomeEffect DepreciationGolden

theorem holder_income_pos (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    0 < (rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ := by
  have hK := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have h0 := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  have hR1 : 1 < rgross α A δ (kstar_d α A β δ) := by nlinarith
  exact mul_pos (by linarith) hK

theorem holder_works_less (α A β δ w φ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hw : 0 < w) (hφ : 0 < φ) :
    lstar w ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ) φ < lstar w 0 φ :=
  LabourIncomeEffect.holder_works_less hw hφ _
    (holder_income_pos α A β δ hα hα1 hA hβ hβ1 hδ0)

theorem holder_idle (α A β δ w φ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hw : 0 < w) (hφ : 0 < φ)
    (hc : w ≤ φ * ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ)) (ℓ : ℝ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    util w ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ) φ ℓ ≤
      util w ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ) φ 0 :=
  corner _ hw (holder_income_pos α A β δ hα hα1 hA hβ hβ1 hδ0) hφ hc ℓ hℓ0 hℓ1

end HolderLabour

#print axioms HolderLabour.holder_income_pos
#print axioms HolderLabour.holder_works_less
#print axioms HolderLabour.holder_idle
