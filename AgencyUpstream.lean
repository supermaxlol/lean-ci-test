/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Upstream agency (Stage 1509)

Roadmap 1467--1516 (Full Formula), Stage 1509: `AgencyUpstream`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedKernelMaximal`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the stated redesign cost now, the stated downstream loss per period, and the horizon.
**Derived:** the net saving threshold for upstream redesign and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedKernelMaximal`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that upstream redesign pays in any particular life or institution; the threshold is derived, the inputs are supplied. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace AgencyUpstream

noncomputable section

abbrev citedKernelMaximal := @WholeDomainSuccessorClosure.kernel_maximal

/-- Net saving of upstream redesign over `n` periods. -/
def upstreamSaving (cost loss n : ℝ) : ℝ := n * loss - cost

theorem upstream_pays_iff (cost loss n : ℝ) :
    0 < upstreamSaving cost loss n ↔ cost < n * loss := by
  unfold upstreamSaving
  constructor <;> intro h <;> linarith

theorem upstream_saving_mono_horizon {cost loss n₁ n₂ : ℝ}
    (hl : 0 ≤ loss) (h : n₁ ≤ n₂) :
    upstreamSaving cost loss n₁ ≤ upstreamSaving cost loss n₂ := by
  unfold upstreamSaving
  nlinarith [mul_le_mul_of_nonneg_right h hl]

/-- NEGATIVE: at a short horizon the redesign cost exceeds the saving. -/
theorem short_horizon_upstream_fails_NEGATIVE :
    upstreamSaving 100 10 1 = -90 ∧ upstreamSaving 100 10 1 < 0 := by
  unfold upstreamSaving
  norm_num

theorem agency_upstream {cost loss n : ℝ} (hl : 0 ≤ loss) (h : cost < n * loss) :
    0 < upstreamSaving cost loss n ∧
    upstreamSaving cost loss n ≤ upstreamSaving cost loss (n + 1) := by
  refine ⟨(upstream_pays_iff cost loss n).2 h, ?_⟩
  unfold upstreamSaving
  nlinarith

theorem witness_concrete :
    upstreamSaving 100 10 20 = 100 ∧ 0 < upstreamSaving 100 10 20 := by
  unfold upstreamSaving
  norm_num

end

end AgencyUpstream

#print axioms AgencyUpstream.upstreamSaving
#print axioms AgencyUpstream.upstream_pays_iff
#print axioms AgencyUpstream.short_horizon_upstream_fails_NEGATIVE
#print axioms AgencyUpstream.agency_upstream
#print axioms AgencyUpstream.witness_concrete
#print axioms AgencyUpstream.citedKernelMaximal
