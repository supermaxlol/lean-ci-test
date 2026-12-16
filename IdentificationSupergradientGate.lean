/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares
import LucasTransversality
import ConcaveDecentral
import RamseyConcave

/-!
# Identification and supergradient gate (Stage 1686, Gate M47)

Roadmap closure 1667--1696, Milestone 47, Stage 1686:
`IdentificationSupergradientGate`. Separate draft; not integrated
and not published. Classified COMPOSE by the overlap audit; sibling
drafts 1677--1685 are not imported, so the gate restates their
conclusions from the published base in one statement with the
supplied-vs-derived table updated leg by leg. A gate that merely
conjoined subsystem theorems without the residuals would not be
closure; the residuals are inside the statement's hypotheses and
the NEGATIVEs.

**Results.** `m47_gate_PARTIAL`: (i) `κ` identified from equal
saving steps at positive shares plus one level condition;
(ii) CRRA supergradient at general `σ ∈ (0, 1)` on the Stage 1119
domain `x ≥ 0` (Stage 297 composed), i.e. the `σ < 1` leg of
Stage 1682; (iii) one Stage 1119 direction at a supplied
supergradient sequence satisfying Euler/transversality, with the
supergradient leg itself discharged in Stages 1680/1685 for
concave interior-differentiable utility.

**Built on.** Stage 909 `ConstrainedShares.saveStep`; Stage 297
`LucasTransversality.power_sg_nonneg`; Stage 1119
`ConcaveDecentral.planner_is_equilibrium`, all composed in proof.

**Supplied vs derived (Gate M47 table).**

| Object | Status after M47 |
| --- | --- |
| `κ` level | Derived given successor shares + level condition (1679); scale fibre exact (1677--1678); level condition itself supplied |
| Supergradients, concave interior differentiable | Derived (1680/1685) |
| Supergradients, CRRA general `σ > 0`, `σ ≠ 1` | Derived interiorly (1682); `x ≥ 0` only `σ < 1`; log as limit (1683) |
| Supergradients at corners | Can fail (1681 NEGATIVE) |
| Transversality on infinite tuple | Derived (1684, Stage 1272) |
| Ramsey Euler growth + TVC in Stage 1119 | Supplied; envelope theorem open |
| Interiority of Class B optimum | Open |

**NEGATIVE.** `gate_residuals_NEGATIVE`: scale fibre (distinct
profiles, same step) and corner non-existence, in one statement --
the two residuals the gate does not close.

**Non-vacuity.** `witness_concrete`: identification hypotheses at
`κ = β = (1, 2)` and CRRA support at `σ = 1/2`, `c = 4`.

**Status: PARTIAL (COMPOSE, Gate M47 conditional).** Identification
is exact modulo one named level condition; supergradient existence
is general-concave interior, not CRRA-only; tuple transversality
is derived. Euler growth, Ramsey TVC, interiority and the level
condition remain supplied/open exactly as tabled.

**Not claimed.** Unconditional joint fixed point, envelope
theorem, or identification from successor shares alone.
-/

namespace IdentificationSupergradientGate

open Filter Topology

variable {I : Type*} [Fintype I]

/-- **Gate headline (COMPOSE, PARTIAL).** Identification leg,
CRRA supergradient leg, and one decentralisation leg at named
hypotheses; residuals are the hypotheses themselves. -/
theorem m47_gate_PARTIAL {κ β x : I → ℝ}
    (hx : ∀ i, 0 < x i)
    (hβ : (∑ j, β j * x j) ≠ 0)
    (hstep : ConstrainedShares.saveStep κ x
      = ConstrainedShares.saveStep β x)
    (hlevel : ∑ i, κ i = ∑ i, β i)
    (hsumβ : (∑ i, β i) ≠ 0)
    {σ c : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c)
    {α A δ βd : ℝ} {u : ℝ → ℝ} {k d : ℕ → ℝ}
    (hβd : 0 ≤ βd) (hk : ∀ t, 0 < k t)
    (hsg : ∀ t, ∀ y : ℝ, 0 ≤ y →
      u y ≤ u (RamseySufficient.cons α A δ k t)
        + d t * (y - RamseySufficient.cons α A δ k t))
    (hd : ∀ t, 0 ≤ d t)
    (heu : ∀ t, d t
      = βd * ConcaveDecentral.Rp α A δ k (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => βd ^ T * d T * k (T + 1))
      atTop (𝓝 0))
    {a' : ℕ → ℝ} (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 ≤ RamseyDecentral.hcons
      (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k) a' t)
    (U U' : ℝ)
    (hU : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        βd ^ t * u (RamseySufficient.cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        βd ^ t * u (RamseyDecentral.hcons
          (ConcaveDecentral.Rp α A δ k)
          (ConcaveDecentral.wp α A k) a' t)) atTop (𝓝 U')) :
    κ = β ∧
    (∀ y : ℝ, 0 ≤ y →
      1 / (1 - σ) * y ^ (1 - σ)
        ≤ 1 / (1 - σ) * c ^ (1 - σ) + c ^ (-σ) * (y - c)) ∧
    U' ≤ U := by
  have hκsum : (∑ j, κ j * x j) ≠ 0 := by
    intro hzero
    apply hβ
    have hβx : ∀ i, β i * x i = 0 := by
      intro i
      have hi := congrFun hstep i
      unfold ConstrainedShares.saveStep at hi
      rw [hzero, div_zero] at hi
      exact (div_eq_zero_iff.mp hi.symm).resolve_right hβ
    exact Finset.sum_eq_zero fun i _ => hβx i
  have hκ : ∀ i, κ i
      = ((∑ j, κ j * x j) / (∑ j, β j * x j)) * β i := by
    intro i
    have hi := congrFun hstep i
    unfold ConstrainedShares.saveStep at hi
    have hcross : κ i * x i * (∑ j, β j * x j)
        = β i * x i * (∑ j, κ j * x j) :=
      (div_eq_div_iff hκsum hβ).mp hi
    have hcancel : κ i * (∑ j, β j * x j)
        = β i * (∑ j, κ j * x j) := by
      apply mul_right_cancel₀ (hx i).ne'
      linarith [hcross]
    field_simp
    linarith [hcancel]
  have hlam1 : (∑ j, κ j * x j) / (∑ j, β j * x j) = 1 := by
    have hsum : ((∑ j, κ j * x j) / (∑ j, β j * x j))
        * (∑ i, β i) = ∑ i, β i := by
      calc ((∑ j, κ j * x j) / (∑ j, β j * x j)) * (∑ i, β i)
          = ∑ i, ((∑ j, κ j * x j) / (∑ j, β j * x j)) * β i :=
            Finset.mul_sum _ _ _
        _ = ∑ i, κ i :=
            Finset.sum_congr rfl fun i _ => (hκ i).symm
        _ = ∑ i, β i := hlevel
    have hmul : (∑ i, β i)
          * ((∑ j, κ j * x j) / (∑ j, β j * x j))
        = (∑ i, β i) * 1 := by
      linear_combination hsum
    exact mul_left_cancel₀ hsumβ hmul
  refine ⟨funext fun i => by rw [hκ i, hlam1, one_mul], fun y hy => ?_,
    (ConcaveDecentral.planner_is_equilibrium hβd u hk hsg hd heu
      htvc h0 ha' hc' U U' hU hU').1⟩
  have h := LucasTransversality.power_sg_nonneg (1 - σ) y c
    (by linarith) (by linarith) hy hc
  have hsg' : c ^ (1 - σ - 1) = c ^ (-σ) := by
    congr 1
    ring
  rwa [hsg'] at h

/-- **NEGATIVE.** The gate's two residuals: scale fibre and corner
non-existence. -/
theorem gate_residuals_NEGATIVE :
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 2 else 4)
        (fun _ => 1 / 2)
      = ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 1 else 2) (fun _ => 1 / 2) ∧
    (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 4)
      ≠ (fun i : Fin 2 => if i = 0 then 1 else 2) ∧
    ¬ ∃ d : ℝ, 0 ≤ d ∧ ∀ y : ℝ, 0 ≤ y →
        Real.sqrt y ≤ Real.sqrt 0 + d * (y - 0) := by
  refine ⟨?_, fun h => by
    have := congrFun h 0
    norm_num at this, ?_⟩
  · funext i
    fin_cases i <;>
      simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
        Finset.sum_range_succ] <;> norm_num
  · rintro ⟨d, hd, h⟩
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    have hpos : (0 : ℝ) < 1 / (d + 1) := div_pos one_pos hd1
    have hx := h ((1 / (d + 1)) ^ 2) (sq_nonneg _)
    rw [Real.sqrt_sq hpos.le, Real.sqrt_zero, sub_zero, zero_add] at hx
    have hfrac : d / (d + 1) < 1 := (div_lt_one hd1).mpr (by linarith)
    have hlt : d * ((1 / (d + 1)) ^ 2) < 1 / (d + 1) := by
      have heq : d * ((1 / (d + 1)) ^ 2)
          = (d / (d + 1)) * (1 / (d + 1)) := by
        field_simp [hd1.ne']
      rw [heq]
      calc (d / (d + 1)) * (1 / (d + 1))
          < 1 * (1 / (d + 1)) := mul_lt_mul_of_pos_right hfrac hpos
        _ = 1 / (d + 1) := one_mul _
    linarith

/-- **Non-vacuity witness.** CRRA support leg at `σ = 1/2`,
`c = 4`, from Stage 297. -/
theorem witness_concrete :
    ∀ y : ℝ, 0 ≤ y →
      1 / (1 - 1 / 2 : ℝ) * y ^ (1 - 1 / 2 : ℝ)
        ≤ 1 / (1 - 1 / 2 : ℝ) * (4 : ℝ) ^ (1 - 1 / 2 : ℝ)
          + (4 : ℝ) ^ (-(1 / 2) : ℝ) * (y - 4) := by
  intro y hy
  have h := LucasTransversality.power_sg_nonneg (1 - 1 / 2 : ℝ) y 4
    (by norm_num) (by norm_num) hy (by norm_num)
  have hexp : (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) := by norm_num
  simpa only [hexp] using h

end IdentificationSupergradientGate

#print axioms IdentificationSupergradientGate.m47_gate_PARTIAL
#print axioms IdentificationSupergradientGate.gate_residuals_NEGATIVE
#print axioms IdentificationSupergradientGate.witness_concrete
