/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CertifiedAlgorithms

/-!
# Equilibrium computation complexity (Stage 1766)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §9): approximation guarantees for
computing the equilibrium, composing the exact published base
`CertifiedAlgorithms` (Stage 1090; radii-polynomial 858,
computational ownership 1146, implementation 1387, price
discovery 1388 and the 1737 bridge are cited, not reproved --
the local olean bundle cannot co-import 1090 and 1388, so only
1090 is composed in-proof). No equilibrium predicate is redefined and no separate
draft is imported.

**Headline.** Approximation is certified with exact error
control, in three separate legs. (i) Bisection leg: for every
initial width `w > 0` and tolerance `ε > 0` some finite number
of halvings reaches width at most `ε`
(`bisection_reaches_epsilon`, composing
`CertifiedAlgorithms.bisection_width`). (ii) Certificate leg:
lower/upper certificates within `ε` pin the true gross output
within `ε` of each (`certified_epsilon_pin`, composing
`CertifiedAlgorithms.certified_bounds`). (iii) Iterate leg: the
`n`-th iterate is itself a lower certificate, so against any
upper certificate it bounds true gross output from below
(`iterate_certificate_pin`, composing
`CertifiedAlgorithms.iterate_lower` with `certified_bounds`) --
the computable iterate needs no trust, only the certificate
check.

**Kill criterion applied.** A runtime model, cost per step,
dimension dependence, and any polynomial-time / PPAD-type
classification of the joint tuple would each be a new supplied
field; they are labelled PARTIAL below and the stage stops
there. Step counts here count halvings only; no complexity-class
claim is made.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Matrix `A`, demand `c`, certificates `lo/up`, iterate count `n` | Supplied (base hypotheses/fields) |
| Width `w`, tolerance `ε` | Supplied hypotheses |
| Finite halving count for `ε`; `ε`-pinning by certificates; iterate as lower certificate | Derived in-proof from the named base theorems |
| Runtime/cost model; poly-time or hardness classification; joint-tuple computation | Not claimed; PARTIAL residual |

**NEGATIVE.** `finite_precision_not_exact_NEGATIVE`: whenever
`lo < up`, two distinct candidates both satisfy the certificate
bounds `lo ≤ x ≤ up` -- an `ε`-certificate at finite precision
does not identify the exact equilibrium value.

**Non-vacuity.** `witness_concrete`: width `100` after `7`
halvings is `100/128 ≤ 1`.

**Status: PARTIAL.** The approximation guarantees are exact; the
complexity-classification residual above is not discharged.
-/

namespace EquilibriumComputationComplexity

/-- **Headline (bisection leg).** Finitely many halvings reach
any positive tolerance. -/
theorem bisection_reaches_epsilon {w ε : ℝ}
    (_hw : 0 < w) (hε : 0 < ε) :
    ∃ n : ℕ, CertifiedAlgorithms.width w n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w / ε)
  refine ⟨n, ?_⟩
  rw [CertifiedAlgorithms.bisection_width]
  have hpow : (n : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hlt : w / ε < 2 ^ n := lt_of_lt_of_le hn hpow
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ hpos]
  have := (div_lt_iff₀ hε).mp hlt
  linarith [this.le]

/-- **Headline (certificate leg).** Certificates within `ε` pin
true gross output within `ε` of each certificate. -/
theorem certified_epsilon_pin {G : Type*} [Fintype G]
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : SelfReproduction.Productive A)
    {c x lo up : G → ℝ} {ε : ℝ}
    (hx : ∀ g, x g = SelfReproduction.mulVec A x g + c g)
    (hlo : ∀ g, lo g ≤ SelfReproduction.mulVec A lo g + c g)
    (hup : ∀ g, SelfReproduction.mulVec A up g + c g ≤ up g)
    (hgap : ∀ g, up g - lo g ≤ ε) (g : G) :
    x g - lo g ≤ ε ∧ up g - x g ≤ ε := by
  have h := CertifiedAlgorithms.certified_bounds hA hP hx hlo hup g
  constructor <;> linarith [h.1, h.2, hgap g]

/-- **Headline (iterate leg).** The `n`-th iterate is a lower
certificate: against any upper certificate it bounds true gross
output from below. -/
theorem iterate_certificate_pin {G : Type*} [Fintype G]
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : SelfReproduction.Productive A)
    {c x up : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    (hx : ∀ g, x g = SelfReproduction.mulVec A x g + c g)
    (hup : ∀ g, SelfReproduction.mulVec A up g + c g ≤ up g)
    (n : ℕ) (g : G) :
    SelfReproduction.iter A c n g ≤ x g ∧ x g ≤ up g :=
  CertifiedAlgorithms.certified_bounds hA hP hx
    (fun h => CertifiedAlgorithms.iterate_lower hA hc n h) hup g

/-- **NEGATIVE.** Finite-precision certificates do not identify
the exact value: two distinct candidates satisfy the bounds. -/
theorem finite_precision_not_exact_NEGATIVE {lo up : ℝ}
    (h : lo < up) :
    ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ lo ≤ x₁ ∧ x₁ ≤ up ∧
      lo ≤ x₂ ∧ x₂ ≤ up :=
  ⟨lo, up, ne_of_lt h, le_refl lo, h.le, h.le, le_refl up⟩

/-- **Non-vacuity witness.** Width `100` after `7` halvings. -/
theorem witness_concrete :
    CertifiedAlgorithms.width 100 7 = 100 / 128 ∧
    CertifiedAlgorithms.width 100 7 ≤ 1 := by
  rw [CertifiedAlgorithms.bisection_width]
  norm_num

end EquilibriumComputationComplexity

#print axioms
  EquilibriumComputationComplexity.bisection_reaches_epsilon
#print axioms
  EquilibriumComputationComplexity.certified_epsilon_pin
#print axioms
  EquilibriumComputationComplexity.iterate_certificate_pin
#print axioms
  EquilibriumComputationComplexity.finite_precision_not_exact_NEGATIVE
#print axioms EquilibriumComputationComplexity.witness_concrete
