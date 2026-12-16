/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import NonStationaryEquilibrium
import OwnerSavingPath
import TransitionDividendLabour

/-!
# Path identification for Stage 1650 (Stage 1700)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `path_identification1650_PARTIAL` restates the Stage 1650 join (1038 non-constant path, 1117 dated owner rule, 1179 labour clearing at the path wage) and adds the identification obstruction in-headline: the supplied constant share `e.s` cannot agree with the owner rule at two capital-output ratios. Identification of the three paths is therefore characterised as blocked, not achieved.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1117 constant-share contrapositive, as in Stage 1650.

**Non-vacuity.** Stage 1179 labour clearing at concrete wage `2`, as in Stage 1650.

**Status: PARTIAL (BRIDGE). Obstruction characterised; path identification NOT closed — a dated-share equilibrium replacing constant `e.s` is still required.**
-/

namespace PathIdentification1650

theorem path_identification1650_PARTIAL {I : Type*}
    [Fintype I] (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) (hμ : ∀ i, 0 < e.μ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (hne : e.K0 ≠ Ks)
    {β : ℝ} (hβ : 0 < β) (_hβ1 : β < 1)
    (θ : ℕ → I → ℝ) (hθ : ∀ t i, 0 ≤ θ t i) :
    InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
        (IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.Lp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.rp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.γp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.ℓp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.xp e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
          e.K0 e.x0) ∧
      ¬ (∀ t, IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t
          = e.K0) ∧
      (∀ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ' x' : ℕ → I → ℝ,
        InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ
            e.lam K' L' w' r' γ' ℓ' x' →
        K' 0 = e.K0 → x' 0 = e.x0 →
        K' = IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0) ∧
      (∀ t, OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
            (t + 1)
          = (e.α * β - (1 - β) * (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t
              / OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                  (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                    t))
            * OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t)
            + (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                  t) ∧
      (∀ t, ∃! L : ℝ, 0 < L ∧
        DividendHours.supply
          (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t)
          e.μ e.φ (θ t) L = L) ∧
      (∀ K1 Y1 r1 K2 Y2 r2 : ℝ, 0 < Y1 → 0 < Y2 →
        r1 * K1 = e.α * Y1 → r2 * K2 = e.α * Y2 →
        K1 / Y1 ≠ K2 / Y2 →
        ¬ (e.s * Y1 + (1 - e.δ) * K1 = β * (1 - e.δ + r1) * K1 ∧
          e.s * Y2 + (1 - e.δ) * K2
            = β * (1 - e.δ + r2) * K2)) := by
  have : Nonempty I := V.nonempty
  obtain ⟨E, hnonconst, huniq⟩ :=
    NonStationaryEquilibrium.exists_nonstationary V.hyp V.hs V.hδ
      V.hδ1 V.hl0 hl V.hκ S V.hK0 hne V.hx0
  have hw : ∀ t, 0 < IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s
      e.δ e.K0 t := by
    intro t
    rw [E.wage_eq t]
    exact (FactorPrices.prices_pos e.A e.α _ _ V.hα V.hα1 V.hA
      (E.K_pos t) (E.L_pos t)).1
  refine ⟨E, hnonconst, huniq, ?_, ?_, ?_⟩
  · intro t
    exact OwnerSavingPath.saving_share V.hyp hβ V.hδ1.le V.hK0 t
  · intro t
    exact TransitionDividendLabour.labour_transition_exists hw hμ
      V.hφ hθ t
  · intro K1 Y1 r1 K2 Y2 r2 hY1 hY2 h1 h2 hne ⟨e1, e2⟩
    exact hne (OwnerSavingPath.constant_share_negative _hβ1 V.hδ1
      hY1 hY2 h1 h2 e1 e2)

theorem constant_share_not_owner_rule_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem witness_concrete :
    ∃! L : ℝ, 0 < L ∧
      DividendHours.supply ((fun _ : ℕ => (2 : ℝ)) 0)
        (1 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
        ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) 0) L = L :=
  TransitionDividendLabour.labour_transition_exists
    (μ := (1 : Fin 1 → ℝ)) (φ := (1 : Fin 1 → ℝ))
    (w := fun _ : ℕ => (2 : ℝ)) (θ := fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ))
    (by intro t; norm_num)
    (by intro i; rw [Pi.one_apply]; norm_num)
    (by intro i; rw [Pi.one_apply]; norm_num)
    (by intro t i; exact le_refl 0) 0

end PathIdentification1650

#print axioms PathIdentification1650.path_identification1650_PARTIAL
#print axioms PathIdentification1650.constant_share_not_owner_rule_NEGATIVE
#print axioms PathIdentification1650.witness_concrete
