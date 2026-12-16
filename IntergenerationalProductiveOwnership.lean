/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import EndogenousWealthDistribution

/-!
# Intergenerational productive ownership (Stage 1435)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1435:
inheritance and ownership distribution without wages as the primary
acquisition route. A parent's share is split equally among heirs;
repeated splitting dilutes each line unless issuance replenishes it.

**Results.**

* `inheritance_preserves_total`: `k` heirs each receiving `x / k`
  hold `x` in total.
* `heir_dividend`: each heir's dividend is the inherited share times
  profit, positive when share and profit are positive.
* `dilution_over_generations`: splitting in two each generation, a
  line's share is `x / 2^t` and tends to zero.
* `more_heirs_smaller_share`: at fixed parental share, more heirs
  means a weakly smaller share each.
* `no_inheritance_no_share_NEGATIVE` (NEGATIVE): a household line with
  zero parental share and pro-rata issuance stays at zero across
  generations; inheritance transmits ownership, it does not create it.
* `witness_concrete`: share `1/2` split between two heirs gives each
  `1/4`, dividend `20` at profit `80`.

**Supplied:** parental share, heir count, profit, generations, growth.
**Derived:** adding-up of inheritance, heir dividends, dilution limit,
heir-count comparison, the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.pro_rata_preserves` (Stage 251),
cited as proved there; equal issuance as the replenishment route is
Stage 1429/1434, prose-cited.

**Status: PARTIAL.** Equal-split inheritance arithmetic is proved as
stated. Not yet joined: unequal bequests, estate taxation, marriage
and household formation, mortality and population dynamics.

**Not claimed.** No claim about inheritance law, family structure, or
any real intergenerational distribution.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`EndogenousWealthDistribution.inheritance_joined`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace IntergenerationalProductiveOwnership

noncomputable section

open Filter Topology

/-- Share of each heir when `x` is split equally among `k` heirs. -/
def heirShare (x : ℝ) (k : ℕ) : ℝ := x / k

theorem inheritance_preserves_total (x : ℝ) (k : ℕ) (hk : k ≠ 0) :
    k * heirShare x k = x := by
  unfold heirShare
  field_simp

theorem heir_dividend (x profit : ℝ) (k : ℕ) (hk : 0 < k)
    (hx : 0 < x) (hp : 0 < profit) :
    0 < heirShare x k * profit := by
  apply mul_pos _ hp
  unfold heirShare
  exact div_pos hx (by exact_mod_cast hk)

theorem dilution_over_generations (x : ℝ) :
    Tendsto (fun t : ℕ => x / 2 ^ t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := h.mul_const x
  simp only [zero_mul] at h2
  refine h2.congr (fun t => ?_)
  rw [div_pow, one_pow]
  ring

theorem more_heirs_smaller_share (x : ℝ) (hx : 0 ≤ x) (k m : ℕ)
    (hk : 0 < k) (hkm : k ≤ m) :
    heirShare x m ≤ heirShare x k := by
  unfold heirShare
  apply div_le_div_of_nonneg_left hx (by exact_mod_cast hk)
  exact_mod_cast hkm

/-- NEGATIVE: zero inherited share with pro-rata issuance stays zero. -/
theorem no_inheritance_no_share_NEGATIVE (growth target : ℝ)
    (hg : 1 + growth ≠ 0) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 target 0 t = 0 :=
  AutomationOwnership.pro_rata_preserves growth target 0 hg t

theorem witness_concrete :
    heirShare (1 / 2) 2 = 1 / 4 ∧ heirShare (1 / 2) 2 * 80 = 20 ∧
    2 * heirShare (1 / 2) 2 = 1 / 2 := by
  refine ⟨by norm_num [heirShare], by norm_num [heirShare],
    by norm_num [heirShare]⟩

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `EndogenousWealthDistribution.inheritance_joined`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {k wmin wmax : ℝ} {x : ℕ → ℝ},
  wmax < k * wmin →
    2 ≤ k →
      0 < wmin →
        0 < wmax →
          0 ≤ x 0 →
            (∀ (t : ℕ), x (t + 1) ≤ wmax / (k * wmin) * x t) →
              (∀ (t : ℕ), 0 ≤ x t) →
                Filter.Tendsto x Filter.atTop (nhds 0) ∧
                  Filter.Tendsto (Inheritance.divide k (x 0)) Filter.atTop (nhds 0) ∧
                    ∀ (g s0 : ℝ) (n : ℕ), 1 + g ≠ 0 → ControlInheritance.iter g 0 (1 / 2) s0 n = s0 :=
  @EndogenousWealthDistribution.inheritance_joined
#print axioms IntergenerationalProductiveOwnership.headline_bridge

end IntergenerationalProductiveOwnership

#print axioms IntergenerationalProductiveOwnership.inheritance_preserves_total
#print axioms IntergenerationalProductiveOwnership.heir_dividend
#print axioms IntergenerationalProductiveOwnership.dilution_over_generations
#print axioms IntergenerationalProductiveOwnership.more_heirs_smaller_share
#print axioms IntergenerationalProductiveOwnership.no_inheritance_no_share_NEGATIVE
#print axioms IntergenerationalProductiveOwnership.witness_concrete
