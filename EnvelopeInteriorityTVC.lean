/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import Mathlib.Analysis.Convex.Deriv
import RamseyEuler
import LucasTransversality

/-!
# Envelope, interiority and TVC (Stage 1774)

Roadmap 1770--1781, residual 5 (envelope/Euler growth, Ramsey TVC,
Class B interiority). Integrated in v2.34. Canonical discipline: primitives (technology `α A δ`,
patience `β`, curvature `σ`, utility `u`, Inada behaviour) are
supplied; consumption, marginal utility and gross return are
constrained state coordinates (`Constrained` below), never free
outcome fields. Stage 1770 is imported, and
`canonical_tuple_interior_coordinates` states interiority of
capital, compute capital and the claim price, and the dated
saving share equation, at the Stage 1770 canonical tuple,
applying Stage 1770 `equilibrium_derived_coordinates`.
Identification of this stage's Ramsey state with that tuple is
OPEN: the Ramsey state has one capital, one consumption, one
marginal utility and one gross return, with no ownership
shares, prices, ballot, retained, floor, ESC, sector or active
set coordinates, and the canonical tuple has no marginal
utility or gross return coordinate and imposes no Euler
equation. The Euler, envelope and TVC legs therefore do not
yet live on the canonical tuple.
`canonical_tuple_bridge` additionally records Stage 1770's
strong joint equilibrium witness as non-vacuity only; it does
not identify the local headline with that tuple.

**Results.** `envelope_euler_finite_optimum`: at an interior date
of a finite-horizon optimum the Euler equation
`u' c_s = β * u' c_{s+1} * R(k_{s+1})` is derived from optimality,
composing Stage 997 `RamseyEuler.euler` in proof -- Euler growth
is an output here, not a hypothesis. `crra_marginal_hasDerivAt`
and `crra_euler_growth`: for CRRA curvature `σ ≠ 1` marginal
utility is `c ^ (-σ)` at interior `c`, and the Euler equation is
equivalent in content to the growth law `(c' / c) ^ σ = β * R`.
`concave_interior_supergradient`: concave utility differentiable
at interior consumption is supported by its derivative on `x ≥ 0`
(the Stage 1680 argument restated, since sibling drafts are not
imported), so the derived `d` coordinate is a supergradient.
`inada_no_supergradient_at_corner`: under the Inada primitive
(marginal utility unbounded near zero) no finite supergradient
exists at zero consumption, so a corner cannot carry the
supergradient leg -- interiority is forced wherever that leg is
used. `tvc_of_bounded`: Ramsey TVC
`β ^ T * d T * k (T + 1) → 0` derived from `|β| < 1` and bounded
`d T * k (T + 1)`, the bounded-holdings route of Stage 1684 in
Ramsey coordinates.

**Built on.** Stage 997 `RamseyEuler.euler` (composed in proof);
Mathlib `ConcaveOn.le_slope_of_hasDerivAt` /
`slope_le_of_hasDerivAt`; Stage 297
`LucasTransversality.crra_supergradient` composed in
`crra_supergradient_interior`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `α A δ β σ`, utility `u`, concavity, Inada behaviour | Supplied |
| Finite-horizon plan, feasibility, optimality, interior dates | Supplied hypotheses of the envelope leg |
| State coordinates `c`, `d = deriv u c`, `R = rgross … k` | Constrained by `Constrained`, not free fields |
| Euler equation at interior dates | Derived from optimality (Stage 997) |
| CRRA marginal utility and growth law | Derived |
| Supergradient at interior consumption | Derived |
| Absence of a corner supergradient under Inada | Derived |
| Ramsey TVC | Derived only under bounded `d T * k (T + 1)`; unbounded case is the NEGATIVE |
| Interiority of the infinite-horizon Class B optimum itself | Not claimed; Inada excludes a supergradient-carrying corner, it does not construct the optimum |
| Interior capital, compute capital and claim price, and the saving share equation, at the Stage 1770 tuple | Derived there, composing Stage 1770 |
| Identification of the Ramsey state and its Euler leg with the Stage 1770 tuple | OPEN, for the coordinate mismatch stated above |

**NEGATIVE.** `corner_supergradient_NEGATIVE`: square-root
utility at zero consumption has no finite non-negative
supergradient (Stage 1681 boundary restated), and
`tvc_unbounded_NEGATIVE`: with `β = 1 / 2` and
`d T * k (T + 1) = 2 ^ T` the TVC product is constantly `1`, so
boundedness in `tvc_of_bounded` is load-bearing.

**Non-vacuity.** `witness_concrete`: CRRA `σ = 2`, `c = 1`,
`c' = 2`, `β * R = 4` satisfies the marginal Euler equation and
the growth law `(2 / 1) ^ 2 = 4`, with positive marginal utility.

**Status: PARTIAL.** Envelope Euler growth is derived at interior
dates of a finite optimum, CRRA growth and interior
supergradients are derived, Inada excludes the corner
supergradient, and Ramsey TVC is derived under bounded holdings.
Remaining: interiority/existence for the infinite-horizon joint
tuple, TVC identification at that tuple, and identification of
the Ramsey Euler leg with the Stage 1770 tuple, OPEN above. Quoting this as unconditional Class B
decentralisation overclaims by those legs.

**Kill criterion.** If Euler growth or TVC has to re-enter as a
hypothesis of the capstone, or interiority needs a supplied
outcome field, this stage stays PARTIAL and the capstone wording
must say so.

**Not claimed.** An envelope theorem for a value function
(differentiability of `V`), supergradients at corners, or that
corners do not arise in any particular optimum.
-/

namespace EnvelopeInteriorityTVC

open Filter Topology

/-- Supplied primitives only: technology, patience, curvature. -/
structure Primitives where
  α : ℝ
  A : ℝ
  δ : ℝ
  β : ℝ
  σ : ℝ

/-- Constrained state coordinates: capital, consumption, marginal
utility and gross return. The last three are pinned by
`Constrained`; they are not free outcome fields. -/
structure State where
  k : ℝ
  c : ℝ
  d : ℝ
  R : ℝ

/-- The constraint pinning the outcome coordinates of a dated
state to primitives and the successor capital coordinate. -/
def Constrained (par : Primitives) (u : ℝ → ℝ) (z z' : State) :
    Prop :=
  z.c = RamseyConcave.fK par.α par.A par.δ z.k - z'.k ∧
    z.d = deriv u z.c ∧
    z.R = DepreciationGolden.rgross par.α par.A par.δ z.k

/-- Interiority of a state coordinate. -/
def Interior (z : State) : Prop := 0 < z.c ∧ 0 < z.k

/-- **Envelope leg (COMPOSE).** Euler growth derived from
finite-horizon optimality at an interior date, Stage 997
`RamseyEuler.euler` in proof. -/
theorem envelope_euler_finite_optimum (α A δ β K0 : ℝ) (T : ℕ)
    (u u' : ℝ → ℝ) (hα : 0 ≤ α) (hβ : 0 < β)
    (k : Fin (T + 1) → ℝ)
    (hk : k ∈ RamseyFinite.feasible α A δ K0 T)
    (hopt : ∀ k' ∈ RamseyFinite.feasible α A δ K0 T,
      RamseyFinite.value α A δ β u T k'
        ≤ RamseyFinite.value α A δ β u T k)
    (s s' : Fin T) (hss : s.succ = s'.castSucc)
    (hpos : 0 < k s.succ)
    (hlt : k s.succ < RamseyConcave.fK α A δ (k s.castSucc))
    (hslack : k s'.succ < RamseyConcave.fK α A δ (k s.succ))
    (hu1 : HasDerivAt u
      (u' (RamseyConcave.fK α A δ (k s.castSucc) - k s.succ))
      (RamseyConcave.fK α A δ (k s.castSucc) - k s.succ))
    (hu2 : HasDerivAt u
      (u' (RamseyConcave.fK α A δ (k s'.castSucc) - k s'.succ))
      (RamseyConcave.fK α A δ (k s'.castSucc) - k s'.succ)) :
    u' (RamseyConcave.fK α A δ (k s.castSucc) - k s.succ) =
      β * u' (RamseyConcave.fK α A δ (k s'.castSucc) - k s'.succ)
        * DepreciationGolden.rgross α A δ (k s'.castSucc) :=
  RamseyEuler.euler α A δ β K0 T u u' hα hβ k hk hopt s s' hss
    hpos hlt hslack hu1 hu2

/-- CRRA utility at curvature `σ ≠ 1`. -/
noncomputable def crraUtility (σ x : ℝ) : ℝ :=
  (x ^ (1 - σ) - 1) / (1 - σ)

/-- **CRRA marginal utility.** At interior consumption the
derivative of CRRA utility is `c ^ (-σ)`, for every `σ ≠ 1`. -/
theorem crra_marginal_hasDerivAt {σ c : ℝ} (hσ : σ ≠ 1)
    (hc : 0 < c) :
    HasDerivAt (crraUtility σ) (c ^ (-σ)) c := by
  have hp : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - σ))
      ((1 - σ) * c ^ (1 - σ - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  have h2 := (h1.sub_const 1).div_const (1 - σ)
  have heq : (1 - σ) * c ^ (1 - σ - 1) / (1 - σ) = c ^ (-σ) := by
    rw [show (1 - σ - 1 : ℝ) = -σ by ring]
    field_simp
  rw [heq] at h2
  exact h2

/-- **CRRA supergradient, interior.** Stage 297
`crra_supergradient` at `p = 1 - σ`, composed in proof: marginal
utility supports CRRA utility at every interior comparison. -/
theorem crra_supergradient_interior {σ c : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) (hc : 0 < c) :
    0 < c ^ (-σ) ∧ ∀ x : ℝ, 0 < x →
      crraUtility σ x ≤ crraUtility σ c + c ^ (-σ) * (x - c) := by
  refine ⟨Real.rpow_pos_of_pos hc _, fun x hx => ?_⟩
  have hp : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ1)
  have h := LucasTransversality.crra_supergradient (1 - σ) x c
    (by linarith) hp hx hc
  have hsg : c ^ (1 - σ - 1) = c ^ (-σ) := by
    congr 1
    ring
  rw [hsg] at h
  unfold crraUtility
  have hdiv : ∀ y : ℝ, (y - 1) / (1 - σ)
      = 1 / (1 - σ) * y - 1 / (1 - σ) := fun y => by
    field_simp
  rw [hdiv, hdiv]
  linarith [h]

/-- **CRRA Euler growth law.** The marginal Euler equation at
interior consumption is the growth law `(c' / c) ^ σ = β * R`. -/
theorem crra_euler_growth {σ β R c c' : ℝ} (hc : 0 < c)
    (hc' : 0 < c')
    (heu : c ^ (-σ) = β * c' ^ (-σ) * R) :
    (c' / c) ^ σ = β * R := by
  have h1 : (c' / c) ^ σ = c' ^ σ / c ^ σ :=
    Real.div_rpow hc'.le hc.le σ
  have h2 : c ^ (-σ) = (c ^ σ)⁻¹ := by
    rw [Real.rpow_neg hc.le]
  have h3 : c' ^ (-σ) = (c' ^ σ)⁻¹ := by
    rw [Real.rpow_neg hc'.le]
  rw [h2, h3] at heu
  have hcp : (0 : ℝ) < c ^ σ := Real.rpow_pos_of_pos hc σ
  have hc'p : (0 : ℝ) < c' ^ σ := Real.rpow_pos_of_pos hc' σ
  rw [h1]
  field_simp at heu ⊢
  linarith [heu]

/-- **Interior supergradient.** Concave utility differentiable at
interior consumption is supported by its derivative on `x ≥ 0`
(Stage 1680 argument restated). -/
theorem concave_interior_supergradient {u : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (hd : DifferentiableAt ℝ u c) :
    ∀ x : ℝ, 0 ≤ x → u x ≤ u c + deriv u c * (x - c) := by
  intro x hx
  have hconv : ConvexOn ℝ (Set.Ici 0) (-u) := hu.neg
  have hderiv : HasDerivAt (-u) (-deriv u c) c := hd.hasDerivAt.neg
  rcases lt_trichotomy x c with h | h | h
  · have hslope := hconv.slope_le_of_hasDerivAt hx hc.le h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hle := (div_le_iff₀ (by linarith : (0 : ℝ) < c - x)).mp
      hslope
    linarith
  · subst h
    simp
  · have hslope := hconv.le_slope_of_hasDerivAt hc.le hx h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hle := (le_div_iff₀ (by linarith : (0 : ℝ) < x - c)).mp
      hslope
    linarith

/-- Inada primitive: marginal utility is unbounded near zero
consumption. Supplied, with economic meaning; not an outcome. -/
def Inada (u : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ c : ℝ, 0 < c → c < ε → M < deriv u c

/-- **Interiority forced by Inada.** A concave utility with the
Inada primitive, differentiable at interior points, has no finite
supergradient at zero consumption: any supergradient-carrying
state is interior. -/
theorem inada_no_supergradient_at_corner {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hInada : Inada u)
    (hdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ u c) :
    ¬ ∃ d : ℝ, ∀ x : ℝ, 0 ≤ x → u x ≤ u 0 + d * (x - 0) := by
  rintro ⟨d, hd⟩
  obtain ⟨ε, hε, hε'⟩ := hInada d
  set x := ε / 2 with hx_def
  have hx : 0 < x := by linarith
  have hderiv_le : deriv u x ≤ slope u 0 x :=
    hu.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl) hx.le hx (hdiff x hx).hasDerivAt
  rw [slope_def_field] at hderiv_le
  simp only [sub_zero] at hderiv_le
  have hsup := hd x hx.le
  simp only [sub_zero] at hsup
  have hslope_le : (u x - u 0) / x ≤ d := by
    rw [div_le_iff₀ hx]
    linarith
  have hgt := hε' x hx (by linarith)
  linarith

/-- **Ramsey TVC from bounded holdings.** If `|β| < 1` and the
dated product `d T * k (T + 1)` is bounded, transversality holds
in Ramsey coordinates. -/
theorem tvc_of_bounded {β : ℝ} {d k : ℕ → ℝ} (hβ : |β| < 1)
    {M : ℝ} (hM : ∀ T : ℕ, |d T * k (T + 1)| ≤ M) :
    Tendsto (fun T : ℕ => β ^ T * d T * k (T + 1)) atTop
      (𝓝 0) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (g := fun T : ℕ => M * |β| ^ T) (fun T => norm_nonneg _)
  · intro T
    have heq : β ^ T * d T * k (T + 1)
        = β ^ T * (d T * k (T + 1)) := by ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_pow]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM T) (pow_nonneg (abs_nonneg β) T)
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg β) hβ
    simpa using h.const_mul M

/-- **NEGATIVE: corner supergradient can fail.** Square-root
utility at zero consumption has no finite non-negative
supergradient, so interiority cannot be dropped. -/
theorem corner_supergradient_NEGATIVE :
    ¬ ∃ d : ℝ, 0 ≤ d ∧ ∀ x : ℝ, 0 ≤ x →
        Real.sqrt x ≤ Real.sqrt 0 + d * (x - 0) := by
  rintro ⟨d, hd, h⟩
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

/-- **NEGATIVE: TVC boundedness is load-bearing.** At `β = 1 / 2`
with unbounded `d T * k (T + 1) = 2 ^ T` the TVC product is `1`
at every date and does not tend to zero. -/
theorem tvc_unbounded_NEGATIVE :
    ¬ Tendsto (fun T : ℕ => (1 / 2 : ℝ) ^ T * (2 : ℝ) ^ T)
      atTop (𝓝 0) := by
  have heq : (fun T : ℕ => (1 / 2 : ℝ) ^ T * (2 : ℝ) ^ T)
      = fun _ : ℕ => 1 := by
    funext T
    rw [← mul_pow]
    norm_num
  rw [heq]
  simp

/-- **Non-vacuity witness.** CRRA `σ = 2`, consumption `1 → 2`,
`β * R = 4`: marginal Euler equation and growth law both hold
with positive marginal utility. -/
theorem witness_concrete :
    (0 : ℝ) < (1 : ℝ) ^ (-2 : ℝ) ∧
    (1 : ℝ) ^ (-2 : ℝ) = 4 * (2 : ℝ) ^ (-2 : ℝ) ∧
    ((2 : ℝ) / 1) ^ (2 : ℝ) = 4 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [Real.rpow_natCast]
  · norm_num [Real.rpow_natCast]

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. This does not identify
the headline above with that tuple. Identification is OPEN. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

/-- **Interior coordinates at the Stage 1770 canonical
tuple.** At any Stage 1770 joint equilibrium, at every date
productive and compute capital and the ownership-claim price
are positive, and the corrected successor saving leg holds.
This applies Stage
1770 `equilibrium_derived_coordinates`; the Euler equation of
this stage is not thereby stated on that tuple, which has no
marginal utility coordinate. -/
theorem canonical_tuple_interior_coordinates
    {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
    {par : CanonicalJointTuple.Primitives I J}
    {z : ℕ → CanonicalJointTuple.JointState I G J}
    (h : CanonicalJointTuple.JointEquilibrium par z) (t : ℕ) :
    0 < (z t).K ∧ 0 < (z t).Kc ∧ 0 < (z t).ph ∧
      (1 - par.delta) * (z t).K + (z t).s * (z t).Y
        = (∑ i, par.beta i * (z t).x i)
          * ((1 - par.delta) * (z t).K + (z t).div
            + (z t).retained) := by
  obtain ⟨hs, -, -, -, -, -⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates h t
  exact ⟨(h.viable t).1, (h.viable t).2, (h.date t).ph_pos, hs⟩

#print axioms
  EnvelopeInteriorityTVC.canonical_tuple_interior_coordinates

end EnvelopeInteriorityTVC

#print axioms
  EnvelopeInteriorityTVC.envelope_euler_finite_optimum
#print axioms EnvelopeInteriorityTVC.crra_marginal_hasDerivAt
#print axioms
  EnvelopeInteriorityTVC.crra_supergradient_interior
#print axioms EnvelopeInteriorityTVC.crra_euler_growth
#print axioms
  EnvelopeInteriorityTVC.concave_interior_supergradient
#print axioms
  EnvelopeInteriorityTVC.inada_no_supergradient_at_corner
#print axioms EnvelopeInteriorityTVC.tvc_of_bounded
#print axioms
  EnvelopeInteriorityTVC.corner_supergradient_NEGATIVE
#print axioms EnvelopeInteriorityTVC.tvc_unbounded_NEGATIVE
#print axioms EnvelopeInteriorityTVC.witness_concrete
#print axioms EnvelopeInteriorityTVC.canonical_tuple_bridge
