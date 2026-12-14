import FixedPointTheorems.brouwer
import EquilibriumContinuity

/-! Stage 704 (draft): the within-period effort fixed point (681's open item).

In 681 contract values `m_j` are a state variable updated from realised payoffs: managers learn across dates. The
open question was a within-period CONSISTENT value: contract values `m` set effort, effort and the date's
equilibrium set what a unit is worth, `V(m, x(m))`, and consistency asks `m = V(m, x(m))`, where `x(m)` is the
date's equilibrium outcome (prices, holdings, state wealth) when contracts are written at `m`.

(i)   `effort_fixed`: if a continuous valuation `Φ` maps a box `[lo, hi]` of contract values into itself, a
      consistent `m` exists (Brouwer, via the accepted `FixedPointTheorems.brouwer`).
(ii)  `effort_equilibrium`: the continuity input follows from the equilibrium itself. If the date's equilibrium
      outcome is unique for each `m` (`hU`), the equilibrium set is closed (`hE`), and outcomes lie in a compact set
      (`hK`), then `m ↦ x(m)` is continuous (651's `cont_of_unique`); with a continuous valuation rule `V`, a
      consistent `m` exists in the box.
(iii) `effort_unique`: if the valuation reacts to contract values by less than one for one
      (`‖Φ m − Φ m'‖ ≤ L ‖m − m'‖`, `L < 1`), the consistent `m` is unique, and the master loop (703) can be run with
      the within-period value instead of the learned one, with no selection.

The box: `lo > 0` keeps effort positive; `hi` is any bound on unit payoffs at the effort `hi` induces. On paper for
507 setups: valuation = expected unit payoff at the induced effort, bounded by the technology's payoff range, and
unique outcomes come from 490/522 uniqueness (`sel_unique` with `hinj`); closedness from the finitely many
continuous equalities and weak inequalities of `SelEq` where state wealth is positive (as in 651).
Not claimed: the instance check for every 507 setup in Lean (done on paper, as for 651); uniqueness without the
contraction condition (multiple self-fulfilling effort levels are possible, as with 697's vote profiles).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set

namespace EffortFixedPoint
open EquilibriumContinuity

variable {J : Type*} [Fintype J]

/-- (i) A consistent contract value exists. -/
theorem effort_fixed {lo hi : J → ℝ} (hlh : lo ≤ hi) {Φ : (J → ℝ) → (J → ℝ)}
    (hc : ContinuousOn Φ (Icc lo hi)) (hmap : ∀ m ∈ Icc lo hi, Φ m ∈ Icc lo hi) :
    ∃ m ∈ Icc lo hi, Φ m = m := by
  let f : C(Icc lo hi, Icc lo hi) :=
    ⟨fun x => ⟨Φ x.1, hmap x.1 x.2⟩,
      (hc.comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (Icc lo hi) (convex_Icc lo hi) isCompact_Icc
    ⟨lo, left_mem_Icc.2 hlh⟩ f
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- (ii) Unique equilibria with closed graph and compact range give the continuity, hence a consistent value. -/
theorem effort_equilibrium {X : Type*} [TopologicalSpace X] {Eq : (J → ℝ) → X → Prop}
    (hE : IsClosed {p : (J → ℝ) × X | Eq p.1 p.2}) {x : (J → ℝ) → X} (hU : ∀ m y, Eq m y ↔ y = x m)
    {K : Set X} (hK : IsCompact K) (hxK : ∀ m, x m ∈ K) {V : (J → ℝ) × X → (J → ℝ)} (hV : Continuous V)
    {lo hi : J → ℝ} (hlh : lo ≤ hi) (hmap : ∀ m ∈ Icc lo hi, V (m, x m) ∈ Icc lo hi) :
    ∃ m ∈ Icc lo hi, V (m, x m) = m := by
  have hx : Continuous x := cont_of_unique hE hU hK hxK
  exact effort_fixed hlh (hV.comp (continuous_id.prodMk hx)).continuousOn hmap

/-- (iii) Under a contraction the consistent value is unique. -/
theorem effort_unique {Φ : (J → ℝ) → (J → ℝ)} {L : ℝ} (_hL0 : 0 ≤ L) (hL : L < 1)
    (hlip : ∀ m m', ‖Φ m - Φ m'‖ ≤ L * ‖m - m'‖) {m m' : J → ℝ} (hm : Φ m = m) (hm' : Φ m' = m') :
    m = m' := by
  have h := hlip m m'
  rw [hm, hm'] at h
  have h0 : ‖m - m'‖ = 0 := by
    have := norm_nonneg (m - m')
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end EffortFixedPoint

end

#print axioms EffortFixedPoint.effort_fixed
#print axioms EffortFixedPoint.effort_equilibrium
#print axioms EffortFixedPoint.effort_unique
