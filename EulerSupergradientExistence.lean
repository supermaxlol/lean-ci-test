/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConcaveDecentral
import LucasTransversality
import RamseyConcave

/-!
# Euler supergradient existence (Stage 1634)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1634: `EulerSupergradientExistence`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit. Stage 1633 is dropped as a duplicate
of the landed transversality results and is not created; accordingly
transversality is not re-derived here and remains an explicit
hypothesis below.

Stage 1119 (`ConcaveDecentral.planner_is_equilibrium` and
`equilibrium_is_planner`) decentralises a planner path for any
concave utility, but only conditional on a supplied supergradient
sequence `d`, its Euler equation and transversality. Existence of
such supergradients for the general Class B optimum is explicitly
open there. This stage discharges the supergradient-existence leg on
the interior smooth subclass where it can be discharged from the
base: CRRA power utility with exponent `p ∈ (0, 1)` at strictly
positive consumption, where Stage 297
`LucasTransversality.power_sg_nonneg` gives the explicit
supergradient `c ^ (p - 1)` on the whole half-line `x ≥ 0` that
Stage 1119 quantifies over. The sequence `d` fed into Stage 1119 is
therefore constructed here, not supplied. What is not discharged is
named in the table: the Euler equation in consumption-growth form,
transversality, interiority of the path and convergence of the
utility sums remain hypotheses, and the general concave case
remains open.

**Headline.** `crra_planner_is_equilibrium_derived` and
`crra_equilibrium_is_planner_derived` compose, inside their proofs,
`crra_supergradient_exists` (from Stage 297
`power_sg_nonneg`) with Stage 1119
`ConcaveDecentral.planner_is_equilibrium` and
`ConcaveDecentral.equilibrium_is_planner` at the constructed
sequence `d t = (cons α A δ k t) ^ (p - 1)`. Both directions of the
Stage 1119 decentralisation therefore hold for CRRA utility with
derived, positive supergradients, conditional on the Euler growth
equation and transversality stated for that constructed sequence.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `α`, `A`, `δ`; discount `β`; CRRA exponent `p ∈ (0, 1)` | Supplied parameters |
| Planner path `k`, positivity `0 < k t` | Supplied |
| Interiority `0 < cons α A δ k t` at every date | Supplied hypothesis; the corner NEGATIVE shows it cannot be dropped |
| Supergradient sequence `d t = (cons α A δ k t) ^ (p - 1)` | Derived: constructed here, positivity and the supergradient inequality on `x ≥ 0` proved from Stage 297 |
| Euler equation `d t = β * Rp α A δ k (t + 1) * d (t + 1)` | Supplied in consumption-growth form for the constructed `d`; not derived from planner optimality (no envelope theorem in the base) |
| Transversality `β ^ T * d T * k (T + 1) → 0` | Supplied for the constructed `d`; Stage 1633 is dropped, so no new derivation is claimed here |
| Household holdings `a'`, planner plan `q`, utility limits `U`, `U'` and their convergence | Supplied, exactly as in Stage 1119 |
| Household optimality `U' ≤ U` and budget identity at path prices; planner optimality `U' ≤ U` | Derived (Stage 1119 at the constructed `d`) |
| Supergradients for general concave or Class B utility; interiority of the Class B optimum; endogenous labour and share dynamics | Not claimed; open exactly as Stage 1119 left them |

**NEGATIVE.** Two boundaries. `no_supergradient_at_corner_NEGATIVE`:
at zero consumption the square-root utility (the `p = 1 / 2` member
up to the factor `2`) has no finite supergradient at all, so the
interiority hypothesis is load-bearing and supergradient existence
cannot be extended to corners by continuity.
`log_candidate_fails_at_zero_NEGATIVE`: the log supergradient
`1 / c`, valid on `x > 0` by Stage 297 `log_sg`, does not satisfy
the Stage 1119 inequality on the stated domain `x ≥ 0` at `c = 1`,
because the `Real.log 0 = 0` convention makes the inequality fail
at `x = 0`. Log utility therefore does not discharge Stage 1119
through this route without a domain change; CRRA power utility
does, which is why the headline is stated for `p ∈ (0, 1)`.

**Non-vacuity.** `witness_concrete` instantiates the derived
supergradient at `p = 1 / 2`, `c = 4`: a positive supergradient
exists there and satisfies the Euler relation at `β = 1 / 2`,
`R = 2` with constant consumption. The planner-path hypotheses of
the headline (Euler growth along a path, transversality, utility
convergence) remain supplied data and are not witnessed here.

**Status: PARTIAL (COMPOSE).** Supergradient existence is proved
and composed into both Stage 1119 directions on the interior CRRA
subclass. This is not an envelope theorem, not supergradient
existence for the general Class B optimum, and not an unconditional
decentralisation: Euler growth, transversality and interiority are
supplied exactly as tabled, and the corner and log-boundary
NEGATIVEs delimit where the construction stops.
-/

namespace EulerSupergradientExistence

open Filter Topology

/-- CRRA power utility with exponent `p`: `x ^ p / p`. For
`p ∈ (0, 1)` this is the Stage 297 utility whose supergradient at
positive consumption is explicit on the whole half-line. -/
noncomputable def crraUtility (p x : ℝ) : ℝ := 1 / p * x ^ p

/-- The constructed Euler supergradient at consumption `c` for
CRRA exponent `p`: marginal utility `c ^ (p - 1)`. -/
noncomputable def eulerSupergradient (p c : ℝ) : ℝ := c ^ (p - 1)

/-- **Supergradient existence, interior CRRA case.** At strictly
positive consumption the constructed supergradient is positive and
supports CRRA utility at every `x ≥ 0`, the domain Stage 1119
quantifies over. This is Stage 297 `power_sg_nonneg` read at the
constructed value; nothing is supplied. -/
theorem crra_supergradient_exists {p c : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hc : 0 < c) :
    0 < eulerSupergradient p c ∧
      ∀ x : ℝ, 0 ≤ x →
        crraUtility p x ≤ crraUtility p c
          + eulerSupergradient p c * (x - c) :=
  ⟨Real.rpow_pos_of_pos hc _,
    fun x hx =>
      LucasTransversality.power_sg_nonneg p x c hp0 hp1 hx hc⟩

/-- **Log supergradient, interior domain only.** Stage 297
`log_sg`: `1 / c` supports log utility at every `x > 0`. The
restriction to `x > 0` is essential; see the NEGATIVE below. -/
theorem log_supergradient_interior {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, 0 < x → Real.log x ≤ Real.log c + 1 / c * (x - c) :=
  fun x hx => LucasTransversality.log_sg x c hx hc

/-- **NEGATIVE: the log candidate fails on the Stage 1119
domain.** At `c = 1` the candidate supergradient `1` does not
satisfy `Real.log x ≤ Real.log 1 + 1 * (x - 1)` for all `x ≥ 0`:
at `x = 0` the convention `Real.log 0 = 0` gives `0 ≤ -1`. The
Stage 1119 hypothesis `hsg` is therefore not discharged for log
utility by the interior supergradient. -/
theorem log_candidate_fails_at_zero_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x → Real.log x ≤ Real.log 1 + 1 * (x - 1) := by
  intro h
  have h0 := h 0 le_rfl
  simp only [Real.log_zero, Real.log_one] at h0
  norm_num at h0

/-- **Headline (COMPOSE), planner path is a household optimum with
derived supergradients.** For CRRA exponent `p ∈ (0, 1)` and a
positive planner path with strictly positive consumption at every
date, the constructed sequence
`d t = (cons α A δ k t) ^ (p - 1)` is positive and supports utility
on `x ≥ 0` at every date. Conditional on the Euler growth equation
and transversality for that constructed sequence, Stage 1119
`planner_is_equilibrium` gives household optimality at the prices
the path generates, with the budget identity. The supergradient
sequence is derived here; Euler growth and transversality are the
named supplied residuals. -/
theorem crra_planner_is_equilibrium_derived {α A δ β p : ℝ}
    (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hc : ∀ t, 0 < RamseySufficient.cons α A δ k t)
    (heu : ∀ t,
      eulerSupergradient p (RamseySufficient.cons α A δ k t)
        = β * ConcaveDecentral.Rp α A δ k (t + 1)
          * eulerSupergradient p
              (RamseySufficient.cons α A δ k (t + 1)))
    (htvc : Tendsto
      (fun T : ℕ => β ^ T
        * eulerSupergradient p (RamseySufficient.cons α A δ k T)
        * k (T + 1)) atTop (𝓝 0))
    {a' : ℕ → ℝ} (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 ≤ RamseyDecentral.hcons
      (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k)
      a' t)
    (U U' : ℝ)
    (hU : Tendsto
      (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * crraUtility p (RamseySufficient.cons α A δ k t))
      atTop (𝓝 U))
    (hU' : Tendsto
      (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * crraUtility p (RamseyDecentral.hcons
          (ConcaveDecentral.Rp α A δ k)
          (ConcaveDecentral.wp α A k) a' t)) atTop (𝓝 U')) :
    U' ≤ U ∧
      (∀ t, RamseyDecentral.hcons
          (ConcaveDecentral.Rp α A δ k)
          (ConcaveDecentral.wp α A k) k t
        = RamseySufficient.cons α A δ k t) ∧
      ∀ t, 0 < eulerSupergradient p
          (RamseySufficient.cons α A δ k t) ∧
        ∀ x : ℝ, 0 ≤ x →
          crraUtility p x
            ≤ crraUtility p (RamseySufficient.cons α A δ k t)
              + eulerSupergradient p
                  (RamseySufficient.cons α A δ k t)
                * (x - RamseySufficient.cons α A δ k t) := by
  have hsg : ∀ t, ∀ x : ℝ, 0 ≤ x →
      crraUtility p x
        ≤ crraUtility p (RamseySufficient.cons α A δ k t)
          + eulerSupergradient p (RamseySufficient.cons α A δ k t)
            * (x - RamseySufficient.cons α A δ k t) :=
    fun t => (crra_supergradient_exists hp0 hp1 (hc t)).2
  have hd : ∀ t, 0 ≤ eulerSupergradient p
      (RamseySufficient.cons α A δ k t) :=
    fun t => (crra_supergradient_exists hp0 hp1 (hc t)).1.le
  obtain ⟨hmain, hbudget⟩ :=
    ConcaveDecentral.planner_is_equilibrium
      (d := fun t => eulerSupergradient p
        (RamseySufficient.cons α A δ k t))
      hβ (crraUtility p) hk hsg hd heu htvc h0 ha' hc' U U' hU hU'
  exact ⟨hmain, hbudget,
    fun t => ⟨(crra_supergradient_exists hp0 hp1 (hc t)).1,
      hsg t⟩⟩

/-- **Headline (COMPOSE), equilibrium path is a planner optimum
with derived supergradients.** The reverse Stage 1119 direction at
the same constructed sequence: conditional on Euler growth and
transversality for `d t = (cons α A δ k t) ^ (p - 1)`, no feasible
planner plan beats the path in CRRA utility. -/
theorem crra_equilibrium_is_planner_derived {α A δ β p : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 ≤ β)
    (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hc : ∀ t, 0 < RamseySufficient.cons α A δ k t)
    (heu : ∀ t,
      eulerSupergradient p (RamseySufficient.cons α A δ k t)
        = β * ConcaveDecentral.Rp α A δ k (t + 1)
          * eulerSupergradient p
              (RamseySufficient.cons α A δ k (t + 1)))
    (htvc : Tendsto
      (fun T : ℕ => β ^ T
        * eulerSupergradient p (RamseySufficient.cons α A δ k T)
        * k (T + 1)) atTop (𝓝 0))
    {q : ℕ → ℝ} (h0 : q 0 = k 0) (hq : ∀ t, 0 ≤ q t)
    (hqf : ∀ t, q (t + 1) ≤ RamseyConcave.fK α A δ (q t))
    (U U' : ℝ)
    (hU : Tendsto
      (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * crraUtility p (RamseySufficient.cons α A δ k t))
      atTop (𝓝 U))
    (hU' : Tendsto
      (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * crraUtility p (RamseySufficient.cons α A δ q t))
      atTop (𝓝 U')) :
    U' ≤ U ∧
      ∀ t, 0 < eulerSupergradient p
          (RamseySufficient.cons α A δ k t) ∧
        ∀ x : ℝ, 0 ≤ x →
          crraUtility p x
            ≤ crraUtility p (RamseySufficient.cons α A δ k t)
              + eulerSupergradient p
                  (RamseySufficient.cons α A δ k t)
                * (x - RamseySufficient.cons α A δ k t) := by
  have hsg : ∀ t, ∀ x : ℝ, 0 ≤ x →
      crraUtility p x
        ≤ crraUtility p (RamseySufficient.cons α A δ k t)
          + eulerSupergradient p (RamseySufficient.cons α A δ k t)
            * (x - RamseySufficient.cons α A δ k t) :=
    fun t => (crra_supergradient_exists hp0 hp1 (hc t)).2
  have hd : ∀ t, 0 ≤ eulerSupergradient p
      (RamseySufficient.cons α A δ k t) :=
    fun t => (crra_supergradient_exists hp0 hp1 (hc t)).1.le
  have hmain :=
    ConcaveDecentral.equilibrium_is_planner
      (d := fun t => eulerSupergradient p
        (RamseySufficient.cons α A δ k t))
      hα hα1 hA hβ (crraUtility p) hk hsg hd heu htvc h0 hq hqf
      U U' hU hU'
  exact ⟨hmain,
    fun t => ⟨(crra_supergradient_exists hp0 hp1 (hc t)).1,
      hsg t⟩⟩

/-- **NEGATIVE: no supergradient at the corner.** Square-root
utility at zero consumption has no finite supergradient on
`x ≥ 0`: at `x = (1 / (d + 1)) ^ 2` the required inequality
`Real.sqrt x ≤ d * x` fails for every `d ≥ 0`. Interiority in the
headline is therefore not a technicality; at a corner the Stage
1119 supergradient hypothesis cannot be discharged at all for this
utility, the `p = 1 / 2` member up to scale. -/
theorem no_supergradient_at_corner_NEGATIVE :
    ¬ ∃ d : ℝ, 0 ≤ d ∧ ∀ x : ℝ, 0 ≤ x →
        Real.sqrt x ≤ Real.sqrt 0 + d * (x - 0) := by
  rintro ⟨d, hd, h⟩
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hpos : (0 : ℝ) < 1 / (d + 1) := div_pos one_pos hd1
  have hx := h ((1 / (d + 1)) ^ 2) (sq_nonneg _)
  rw [Real.sqrt_sq hpos.le, Real.sqrt_zero, sub_zero, zero_add] at hx
  have hfrac : d / (d + 1) < 1 :=
    (div_lt_one hd1).mpr (by linarith)
  have hlt : d * ((1 / (d + 1)) ^ 2) < 1 / (d + 1) := by
    have heq : d * ((1 / (d + 1)) ^ 2)
        = (d / (d + 1)) * (1 / (d + 1)) := by
      field_simp [hd1.ne']
    rw [heq]
    calc (d / (d + 1)) * (1 / (d + 1))
        < 1 * (1 / (d + 1)) :=
          mul_lt_mul_of_pos_right hfrac hpos
      _ = 1 / (d + 1) := one_mul _
  linarith

/-- **Non-vacuity witness.** At `p = 1 / 2` and consumption `4`
the constructed supergradient is positive, supports CRRA utility
on `x ≥ 0`, and satisfies the Euler relation at discount `1 / 2`
and gross return `2` with constant consumption. -/
theorem witness_concrete :
    ∃ d : ℝ, 0 < d ∧
      (∀ x : ℝ, 0 ≤ x →
        crraUtility (1 / 2) x
          ≤ crraUtility (1 / 2) 4 + d * (x - 4)) ∧
      d = (1 / 2) * 2 * d := by
  obtain ⟨hd, hsg⟩ := crra_supergradient_exists (p := 1 / 2)
    (c := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨eulerSupergradient (1 / 2) 4, hd, hsg, by ring⟩

end EulerSupergradientExistence

#print axioms EulerSupergradientExistence.crra_supergradient_exists
#print axioms EulerSupergradientExistence.log_supergradient_interior
#print axioms EulerSupergradientExistence.log_candidate_fails_at_zero_NEGATIVE
#print axioms EulerSupergradientExistence.crra_planner_is_equilibrium_derived
#print axioms EulerSupergradientExistence.crra_equilibrium_is_planner_derived
#print axioms EulerSupergradientExistence.no_supergradient_at_corner_NEGATIVE
#print axioms EulerSupergradientExistence.witness_concrete
