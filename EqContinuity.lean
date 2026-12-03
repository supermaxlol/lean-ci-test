import KellyClosed
import EqFloors
import EquilibriumContinuity

/-! Stage 729 (draft): continuity of unique period equilibria from primitives (B3 wiring: 722 + 724 + 651).

Parameters `τ ∈ T` move beliefs, payoffs and savings continuously. Under 724's uniform bounds (positive floors on
savings, beliefs and the covering payoff `r0`; ceilings on payoffs, total savings and costs; floors on slopes and
capacities), if every `τ` has exactly one period equilibrium `f τ`, then `f` is continuous.
Proof: 724 puts every equilibrium above the floor `ε` and inside a compact box; 722 makes the floored equilibrium
graph closed; 651 `cont_of_unique` does the rest. No continuity or compactness hypothesis on equilibria is left.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Set

namespace EqContinuity
open OverlapUniqueness OverlapHeteroExistence KellyClosed EqFloors EquilibriumContinuity

variable {Sx J Hh T : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty J] [Nonempty Hh]
  [TopologicalSpace T]

theorem eq_continuous {θ K c : J → ℝ} {πf : T → Hh → Sx → ℝ} {Rf : T → Sx → J → ℝ} {Sf : T → Hh → ℝ}
    (hπc : Continuous πf) (hRc : Continuous Rf) (hSc : Continuous Sf)
    {Rb Smin πmin r0 Sb cm θ0 K0 : ℝ} (hRb : 0 < Rb) (hR0 : ∀ τ s j, 0 ≤ Rf τ s j)
    (hR : ∀ τ s j, Rf τ s j ≤ Rb) (hSm : 0 < Smin) (hS : ∀ τ h, Smin ≤ Sf τ h)
    (hSb : ∀ τ, ∑ h, Sf τ h ≤ Sb) (hπm : 0 < πmin) (hπ : ∀ τ h s, πmin ≤ πf τ h s) (hr0 : 0 < r0)
    (hpay : ∀ τ j, ∃ s, r0 ≤ Rf τ s j) (hcov : ∀ τ s, ∃ j, r0 ≤ Rf τ s j)
    (hθ0 : 0 < θ0) (hθ : ∀ j, θ0 ≤ θ j) (hK0 : 0 < K0) (hK : ∀ j, K0 ≤ K j) (hc : ∀ j, c j ≤ cm)
    {f : T → (J → ℝ) × (Hh → J → ℝ)}
    (hU : ∀ τ x, SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 ↔ x = f τ) : Continuous f := by
  set Qm := max (max (2 * cm) 1) (max (2 * Sb / θ0) (Sb / K0)) with hQm
  have hQ : 0 < Qm := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hKs : 0 < ∑ k, K k :=
    Finset.sum_pos (fun k _ => hK0.trans_le (hK k)) Finset.univ_nonempty
  set ε := min (Smin * (πmin * r0 / (Rb * ∑ k, K k))) (Smin * πmin * r0 / Qm) with hε
  have hεp : 0 < ε := lt_min (by positivity) (by positivity)
  have hfl : ∀ τ (x : (J → ℝ) × (Hh → J → ℝ)), SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 →
      (∀ j, ε ≤ x.1 j) ∧ ∀ h s, ε ≤ W (Rf τ) (x.2 h) s := fun τ x e =>
    ⟨fun j => (min_le_left _ _).trans (price_floor e hRb.le (hR0 τ) (hR τ) hSm.le (hS τ) hπm.le
        (hπ τ) hr0.le (hpay τ) (Classical.arbitrary Hh) j),
      fun h s => (min_le_right _ _).trans (wealth_floor e hQ
        (fun j => price_ceiling e (hSb τ) hθ0 hθ hK0 hK hc j) (hR0 τ) hSm.le (hS τ) hπm.le (hπ τ)
        hr0.le (hcov τ) h s)⟩
  let Eq : T → (J → ℝ) × (Hh → J → ℝ) → Prop := fun τ x =>
    SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 ∧ (∀ j, ε ≤ x.1 j) ∧ ∀ h s, ε ≤ W (Rf τ) (x.2 h) s
  have hE : IsClosed {p : T × (J → ℝ) × (Hh → J → ℝ) | Eq p.1 p.2} :=
    seleq_closed hεp hπc hRc hSc
  have hU' : ∀ τ x, Eq τ x ↔ x = f τ := fun τ x =>
    ⟨fun h => (hU τ x).1 h.1, fun h => ⟨(hU τ x).2 h, hfl τ x ((hU τ x).2 h)⟩⟩
  let box : Set ((J → ℝ) × (Hh → J → ℝ)) :=
    (univ.pi fun _ => Icc 0 Qm) ×ˢ (univ.pi fun _ => univ.pi fun j => Icc 0 (K j))
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hfK : ∀ τ, f τ ∈ box := fun τ => by
    have e := (hU τ (f τ)).2 rfl
    refine ⟨fun j _ => ⟨(e.price_pos j).le, price_ceiling e (hSb τ) hθ0 hθ hK0 hK hc j⟩,
      fun h _ j _ => ⟨(e.kelly h).nonneg j, holding_le e h j⟩⟩
  exact cont_of_unique hE hU' hbox hfK

end EqContinuity

end

#print axioms EqContinuity.eq_continuous
