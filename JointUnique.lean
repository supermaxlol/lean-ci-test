/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!
# The stationary state with chosen labour is unique (Stage 977)

Stage 966 built one joint stationary state: capital per unit of labour `k* = K*_δ`, and total
labour `L*` from Stage 965 at the wage and capital income that `k*` implies.

* `unique`: suppose `k > 0` satisfies the patient holder's Euler condition `β R(k) = 1`, and `L`
  satisfies the labour fixed point `L = L_w + ℓ*(w(k), ρ(k) L, φ)` with `ρ(k) = (R(k) - 1) k`.
  Then `k = k*` and `L = L*`.

So given the parameters, the stationary capital intensity, the wage, the return, total labour and
the holder's hours are all pinned down. There is no second stationary state with chosen labour.

**Not claimed here.** That the economy reaches this state from any start (the transition with
chosen labour is open).
-/

noncomputable section

namespace JointUnique
open ModifiedGoldenRule WageGrant DepreciationGolden LabourChoice HolderFixedPoint
  LabourCapitalCRS

theorem unique (α A β δ φ Lw k L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hk : 0 < k)
    (hR : β * rgross α A δ k = 1)
    (hL : L = Lw + lstar (wage α A k) ((rgross α A δ k - 1) * k * L) φ) :
    k = kstar_d α A β δ ∧
      L = Lstar (wage α A (kstar_d α A β δ))
        ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ) φ Lw := by
  have hk' := golden_unique_d α A β δ k hα hα1 hA hβ hβ1 hδ0 hk hR
  refine ⟨hk', ?_⟩
  subst hk'
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  exact HolderFixedPoint.unique hw hρ.le hφ L hL

end JointUnique

#print axioms JointUnique.unique
