/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionComparison

/-!
# Upstream redesign kernel (Stage 1476)

Full Formula roadmap 1467--1516, Stage 1476: `UpstreamRedesignKernel`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `redesignedMargin`
* `netRedesignGain`
* `margin_increases_iff`
* `redesigned_mono_gain`
* `gain_below_cost_shrinks_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the starting margin, the redesign gain and its cost.
**Derived:** the redesigned margin, the net-gain criterion, and the NEGATIVE.

**Built on.** `ConstitutionComparison`: `no_dominance`, `ownership_vs_debt`. This stage states when an upstream redesign gain net of cost raises a kernel margin; no constitution is redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that redesign is free, or that every redesign enlarges the kernel. Witness numbers are stated
numbers, not measurements.
-/

namespace UpstreamRedesignKernel

noncomputable section

def redesignedMargin (margin : ℝ) (gain : ℝ) (cost : ℝ) : ℝ :=
  margin + gain - cost

def netRedesignGain (gain : ℝ) (cost : ℝ) : ℝ := gain - cost

theorem margin_increases_iff (margin : ℝ) (gain : ℝ) (cost : ℝ) :
    margin < redesignedMargin margin gain cost ↔
      0 < netRedesignGain gain cost := by
  unfold redesignedMargin netRedesignGain
  constructor <;> intro h <;> linarith

theorem redesigned_mono_gain (margin : ℝ) (gain : ℝ) (gain' : ℝ)
    (cost : ℝ) (h : gain ≤ gain') :
    redesignedMargin margin gain cost ≤
      redesignedMargin margin gain' cost := by
  unfold redesignedMargin; linarith

/-- NEGATIVE: positive gain below cost shrinks the margin. -/
theorem gain_below_cost_shrinks_NEGATIVE :
    redesignedMargin 5 1 3 = 3 ∧ redesignedMargin 5 1 3 < 5 ∧
    (0 : ℝ) < 1 := by
  unfold redesignedMargin; norm_num

theorem headline (margin : ℝ) (gain : ℝ) (cost : ℝ)
    (h : 0 < netRedesignGain gain cost) :
    margin < redesignedMargin margin gain cost ∧
    redesignedMargin margin gain cost ≤
      redesignedMargin margin (gain + 1) cost :=
  ⟨(margin_increases_iff margin gain cost).2 h,
   redesigned_mono_gain margin gain (gain + 1) cost (by linarith)⟩

theorem witness_concrete :
    redesignedMargin 2 3 1 = 4 ∧ netRedesignGain 3 1 = 2 := by
  unfold redesignedMargin netRedesignGain; norm_num

/-- Cited landed leg: `ConstitutionComparison.no_dominance`. -/
theorem cited_leg {μ1 : ℝ} {μ2 : ℝ} {T : ℝ} (hμ : μ1 < μ2)
    (hT : 0 < T) {N : ℝ} (hN : 0 < N) :
    μ1 * T / N < μ2 * T / N ∧ (1 - μ2) * T < (1 - μ1) * T :=
  ConstitutionComparison.no_dominance hμ hT hN

#print axioms UpstreamRedesignKernel.redesignedMargin
#print axioms UpstreamRedesignKernel.netRedesignGain
#print axioms UpstreamRedesignKernel.margin_increases_iff
#print axioms UpstreamRedesignKernel.redesigned_mono_gain
#print axioms UpstreamRedesignKernel.gain_below_cost_shrinks_NEGATIVE
#print axioms UpstreamRedesignKernel.headline
#print axioms UpstreamRedesignKernel.witness_concrete
#print axioms UpstreamRedesignKernel.cited_leg

end

end UpstreamRedesignKernel
