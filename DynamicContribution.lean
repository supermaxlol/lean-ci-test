import ConvexContribution

/-! Stage 455 (draft): contributions that feed later-period ownership.

Stages 452/454 gave each household's best one-period contribution. Here contributions buy
ownership. Household `i` starts with `u0 i ≥ 0` units (total `N0 = Σ u0 > 0`), contributes
`c i > 0` every period (e.g. its stage-452 best response `θα/κ_i`, which does not depend on
holdings), and receives one new unit per unit contributed. After `t` periods it holds
`u0 i + t c i` of `N0 + t C` units, `C = Σ c`.

(i) `share_gap`: exactly,
    `share_i(t) − c_i/C = (u0_i C − N0 c_i) / (C (N0 + t C))`;
    the distance from `c_i/C` shrinks like `1/t`.
(ii) `share_limit`: `share_i(t) → c_i / C`. Long-run ownership is set by contribution flows
     (hence by contribution costs and the payout rule through `α`), not by initial
     endowment: initial wealth differences wash out.
(iii) `equal_costs_equalize`: with equal contributions, every share tends to `1/n`.
(iv) `rich_stay_ahead`: the gap keeps its sign, so a household that starts above its
     long-run share stays above it at every finite date (convergence is from one side).

Not proved: contributions that respond to current holdings, or new units priced at a varying
market price rather than one unit per unit contributed. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace DynamicContribution

variable {H : Type*} [Fintype H]

def units (u0 c : H → ℝ) (t : ℕ) (i : H) : ℝ := u0 i + t * c i

def total (u0 c : H → ℝ) (t : ℕ) : ℝ := ∑ i, units u0 c t i

theorem total_eq (u0 c : H → ℝ) (t : ℕ) : total u0 c t = ∑ i, u0 i + t * ∑ i, c i := by
  unfold total units; rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem share_gap {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (t : ℕ) (i : H) :
    units u0 c t i / total u0 c t - c i / ∑ k, c k
      = (u0 i * ∑ k, c k - (∑ k, u0 k) * c i) / ((∑ k, c k) * (∑ k, u0 k + t * ∑ k, c k)) := by
  rw [total_eq]
  have hg : 0 < ∑ k, u0 k + t * ∑ k, c k := by positivity
  unfold units
  field_simp
  ring

theorem share_limit {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (i : H) :
    Tendsto (fun t : ℕ => units u0 c t i / total u0 c t) atTop (𝓝 (c i / ∑ k, c k)) := by
  set C := ∑ k, c k
  set N0 := ∑ k, u0 k
  have hg : Tendsto (fun t : ℕ => C * (N0 + t * C)) atTop atTop := by
    have h1 : Tendsto (fun t : ℕ => (t : ℝ) * C) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hC
    have h2 : Tendsto (fun t : ℕ => N0 + t * C) atTop atTop :=
      tendsto_atTop_add_const_left _ N0 h1
    exact h2.const_mul_atTop hC
  have hd : Tendsto (fun t : ℕ => (u0 i * C - N0 * c i) / (C * (N0 + t * C))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  have e : ∀ t : ℕ, units u0 c t i / total u0 c t
      = c i / C + (u0 i * C - N0 * c i) / (C * (N0 + t * C)) := fun t => by
    rw [← share_gap hN hC t i]; ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := c i / C)).add hd

theorem equal_costs_equalize [Nonempty H] {u0 : H → ℝ} {c0 : ℝ} (hN : 0 < ∑ i, u0 i)
    (hc : 0 < c0) (i : H) :
    Tendsto (fun t : ℕ => units u0 (fun _ => c0) t i / total u0 (fun _ => c0) t) atTop
      (𝓝 (1 / Fintype.card H)) := by
  have hC : 0 < ∑ _k : H, c0 := Finset.sum_pos (fun _ _ => hc) Finset.univ_nonempty
  have h := share_limit hN hC i
  have e : c0 / ∑ _k : H, c0 = 1 / Fintype.card H := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rwa [e] at h

theorem rich_stay_ahead {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (i : H)
    (h0 : c i / ∑ k, c k < u0 i / ∑ k, u0 k) (t : ℕ) :
    c i / ∑ k, c k < units u0 c t i / total u0 c t := by
  rw [← sub_pos, share_gap hN hC t i]
  apply div_pos _ (by positivity)
  rw [div_lt_div_iff₀ hC hN] at h0
  linarith

end DynamicContribution

#print axioms DynamicContribution.total_eq
#print axioms DynamicContribution.share_gap
#print axioms DynamicContribution.share_limit
#print axioms DynamicContribution.equal_costs_equalize
#print axioms DynamicContribution.rich_stay_ahead
