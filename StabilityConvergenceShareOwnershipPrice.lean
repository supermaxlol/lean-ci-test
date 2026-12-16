/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnerSavingPath
import ShareConvergence

/-!
# Stability and convergence: saving share, ownership, price (Stage 1725)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. This stage answers the stability
question left by the gap audit (no convergence of the derived
transition in closure coordinates) at exactly the strength the base
supports, and stops where the kill criterion bites.

**Headline.** Along the Stage 1117 owner path, the dated saving share
`s_t = αβ - (1-β)(1-δ) (K_t / Y_t)` converges to Stage 1106's `s*`
**if and only if** the capital-output ratio `K_t / Y_t` converges to
the stationary ratio `s* / δ` (`share_tendsto_iff_sstar`, composing
Stage 1117 `share_eq_sstar_iff`). Under the same ratio convergence
the rent price converges to `α / (s* / δ)`
(`rent_tendsto_of_ratio`, composing Stage 1117 `rk_mul`, `Ko_pos`,
`Yk_pos`). Ownership shares converge to the equal share geometrically
when the equalising issuance rule has `lam < 1` and issuance is
bounded below (`ownership_converges_geometric`, composing Stage 435
`ShareConvergence.converges` and `path_dev_bound`).

**Kill criterion applied.** Unconditional convergence of the owner
path `Ko` itself for `δ < 1` is not in the base: Stage 1117 states
it as not claimed, and Stage 1009 `LabourConverge.converge_joint`
converges the *constant-`s*` path `capPath`, a different path from
`Ko`. Identifying `capPath` with `Ko`, or adding a supplied
contraction field for `Ko`, would be a new supplied identification;
per the kill criterion this stage labels that residual PARTIAL and
stops. It does not conjoin the constant-share convergence, the
ownership leg (whose issuance path `γ` is not derived from `s_t`
here), and the owner path into one stability claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1006 hypotheses `H`, patience `β`, depreciation `δ`, initial capital `K0 > 0` | Supplied (base hypotheses) |
| Convergence of `K_t / Y_t` to `s* / δ` | Hypothesis of the iff, not a supplied field; equivalence is the theorem |
| Issuance path `γ` with lower bound `g0 > 0`, mixing weight `lam` | Supplied (Stage 435 hypotheses); `γ` not derived from `s_t` |
| `s_t → s*` iff ratio convergence; rent limit; geometric ownership convergence | Derived |
| Unconditional `Ko` convergence for `δ < 1`; identification of `Ko` with Stage 1009 `capPath`; joint stability of the Stage 1656 tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `pro_rata_no_convergence_NEGATIVE`: at `lam = 1` (pure
pro-rata issuance) ownership shares never move (Stage 435
`pro_rata_fixed`), so from `x0 ≠ 1 / n` there is no convergence to
the equal share. Stability of ownership is a property of the
equalising rule, not of issuance as such.

**Non-vacuity.** `witness_concrete`: at `α = β = δ = 1 / 2`,
`s* = 1 / 6`, the stationary ratio is `1 / 3`, and the dated share
at that ratio equals `s*` exactly.

**Status: PARTIAL (BRIDGE).** The convergence question for `s_t` and
the rent is reduced exactly to ratio convergence on the owner path,
and ownership convergence is geometric under its stated rule; the
unconditional owner-path convergence that would discharge the ratio
hypothesis remains open in the base.
-/

namespace StabilityConvergenceShareOwnershipPrice

open Filter Topology

/-- **Headline (BRIDGE, PARTIAL residual named above).** The dated
saving share of Stage 1117 converges to `s*` iff the
capital-output ratio converges to the stationary ratio `s* / δ`. -/
theorem share_tendsto_iff_sstar {I : Type*} [Fintype I]
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (_H : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (_h0 : 0 < K0) :
    Tendsto (fun t => α * β - (1 - β) * (1 - δ) *
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
          OwnerSavingPath.Yk μ m φ A α
            (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ)) ↔
    Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ)) := by
  set c : ℝ := (1 - β) * (1 - δ) with hc
  have hcpos : 0 < c := mul_pos (by linarith) (by linarith)
  have hlim : α * β - c * (LabourConverge.sstar α β δ / δ)
      = LabourConverge.sstar α β δ :=
    (OwnerSavingPath.share_eq_sstar_iff hβ hβ1 hδ hδ1).2 rfl
  constructor
  · intro hshare
    have h1 : Tendsto (fun t => (α * β -
        (α * β - c * (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
          OwnerSavingPath.Yk μ m φ A α
            (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))) / c)
        atTop (𝓝 ((α * β - LabourConverge.sstar α β δ) / c)) :=
      (tendsto_const_nhds.sub hshare).div_const c
    have h3 : (α * β - c * (LabourConverge.sstar α β δ / δ)) * δ
        = LabourConverge.sstar α β δ * δ := by rw [hlim]
    rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hδ.ne'] at h3
    have h2 : (α * β - LabourConverge.sstar α β δ) / c
        = LabourConverge.sstar α β δ / δ := by
      rw [div_eq_iff hcpos.ne', div_mul_eq_mul_div,
        eq_div_iff hδ.ne']
      linarith [h3]
    rw [h2] at h1
    refine h1.congr (fun t => ?_)
    field_simp
    ring
  · intro hratio
    have h1 : Tendsto (fun t => α * β - c *
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
          OwnerSavingPath.Yk μ m φ A α
            (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
        atTop (𝓝 (α * β - c * (LabourConverge.sstar α β δ / δ))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio)
    rwa [hlim] at h1

/-- **Rent price convergence from ratio convergence.** If the
capital-output ratio converges to `s* / δ`, the Stage 1117 rent
converges to `α / (s* / δ)`. -/
theorem rent_tendsto_of_ratio {I : Type*} [Fintype I]
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (H : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0)
    (hratio : Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ))) :
    Tendsto (fun t => OwnerSavingPath.rk μ m φ A α
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (α / (LabourConverge.sstar α β δ / δ))) := by
  have hsstar : 0 < LabourConverge.sstar α β δ :=
    LabourConverge.sstar_pos H.hα hβ hβ1 hδ
  have hlim : Tendsto (fun t => α /
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
          OwnerSavingPath.Yk μ m φ A α
            (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (α / (LabourConverge.sstar α β δ / δ))) :=
    tendsto_const_nhds.div hratio (div_pos hsstar hδ).ne'
  refine hlim.congr' ?_
  filter_upwards with t
  have hK : 0 < OwnerSavingPath.Ko μ m φ A α β δ K0 t :=
    OwnerSavingPath.Ko_pos H hβ hδ1 h0 t
  have hY : 0 < OwnerSavingPath.Yk μ m φ A α
      (OwnerSavingPath.Ko μ m φ A α β δ K0 t) :=
    OwnerSavingPath.Yk_pos H hK
  have hmul := OwnerSavingPath.rk_mul μ m φ A α hK
  rw [div_div_eq_mul_div, div_eq_iff hK.ne']
  linarith [hmul]

/-- **Ownership convergence, geometric (Stage 435 composed).**
Separate leg: the issuance path `γ` is supplied with a positive
lower bound and is not derived from `s_t` in this stage. -/
theorem ownership_converges_geometric (γ : ℕ → ℝ)
    {g0 lam n x0 : ℝ} (hg0 : 0 < g0) (hγ : ∀ t, g0 ≤ γ t)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : n ≠ 0) :
    Tendsto (ShareConvergence.path γ lam n x0) atTop (𝓝 (1 / n)) ∧
      ∀ t, |ShareConvergence.path γ lam n x0 t - 1 / n|
        ≤ ShareConvergence.rho g0 lam ^ t * |x0 - 1 / n| :=
  ⟨ShareConvergence.converges γ hg0 hγ hl0 hl1 hn,
    ShareConvergence.path_dev_bound γ hg0 hγ hl0 hl1.le hn⟩

/-- **NEGATIVE.** Pure pro-rata issuance (`lam = 1`) freezes shares:
from `x0 ≠ 1 / n` there is no convergence to the equal share. -/
theorem pro_rata_no_convergence_NEGATIVE (γ : ℕ → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) {n x0 : ℝ} (hx : x0 ≠ 1 / n) :
    ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n)) := by
  intro h
  have hconst : ShareConvergence.path γ 1 n x0 = fun _ => x0 :=
    funext fun t => ShareConvergence.pro_rata_fixed γ hγ n x0 t
  rw [hconst] at h
  exact hx (tendsto_nhds_unique (l := (atTop : Filter ℕ)) (tendsto_const_nhds (x := x0) (f := (atTop : Filter ℕ))) h)

/-- **Non-vacuity witness.** At `α = β = δ = 1 / 2`: `s* = 1 / 6`,
stationary ratio `1 / 3`, dated share there equals `s*`. -/
theorem witness_concrete :
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) = 1 / 6 ∧
      LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) / (1 / 2) = 1 / 3 ∧
      (1 / 2) * (1 / 2) - (1 - 1 / 2) * (1 - 1 / 2) * (1 / 3)
        = LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) := by
  norm_num [LabourConverge.sstar]

end StabilityConvergenceShareOwnershipPrice

#print axioms
  StabilityConvergenceShareOwnershipPrice.share_tendsto_iff_sstar
#print axioms
  StabilityConvergenceShareOwnershipPrice.rent_tendsto_of_ratio
#print axioms
  StabilityConvergenceShareOwnershipPrice.ownership_converges_geometric
#print axioms
  StabilityConvergenceShareOwnershipPrice.pro_rata_no_convergence_NEGATIVE
#print axioms StabilityConvergenceShareOwnershipPrice.witness_concrete
