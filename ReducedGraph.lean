import ReducedContinuity

/-! Stage 800 (draft, part 2): the reduced date equilibrium is continuous in reserve income and savings (G1).

Fix one date's primitives (`θ, K > 0`, beliefs `π > 0` summing to one, returns `R ≥ 0`, every issue pays in some
state). For `τ = (y, S)` with `y, S > 0` the reduced outcome `red τ` (weights, state wealths `W(u_h)`, issue
volumes) of ANY `IsEq` equilibrium is the same (753), and exists (749).

(i)   `red_spec`: every equilibrium at `τ` has reduced outcome `red τ`.
(ii)  `cond_iff`: on positive weights and prices, `IsEq` is the closed condition `Cond` (slackness written as
      `u (q − resv) = 0`).
(iii) `graph_closed`: on a compact box of parameters and outcomes, the equilibrium set is compact.
(iv)  `reduced_cont`: `red` is continuous on `{y > 0, S > 0}`. -/
noncomputable section
open scoped BigOperators
open Set Finset Topology
open scoped Classical

namespace ReducedGraph
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop MultiIssueUnique ReducedContinuity
  EquilibriumContinuity NegishiHetero

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The reduced outcome of a candidate equilibrium. -/
def Red (R : Sx → J → ℝ) (x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)) : (Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ) :=
  (x.1, fun h s => W R (x.2.2 h) s, fun j => ∑ h, x.2.2 h j)

theorem red_continuous (R : Sx → J → ℝ) : Continuous (Red (Hh := Hh) R) := by
  unfold Red W
  fun_prop

/-- The reduced outcome as a function of `(y, S)`. -/
def red (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (τ : (Hh → ℝ) × (Hh → ℝ)) :
    (Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ) :=
  if h : ∃ x, IsEq θ K c π R τ.1 τ.2 x then Red R (Classical.choose h) else 0

/-- Uniqueness of the reduced outcome (753). -/
theorem red_eq {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y S : Hh → ℝ} (hy : ∀ h, 0 < y h) (hS : ∀ h, 0 < S h)
    {x x' : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R y S x) (hx' : IsEq θ K c π R y S x') :
    Red R x = Red R x' := by
  obtain ⟨hW, hw, -, hV⟩ := multi_unique hθ hπ hR hy hS hx hx'
  unfold Red
  refine Prod.ext hw (Prod.ext ?_ (funext hV))
  funext h s
  exact congrFun (hW h) s

/-- (i) Every equilibrium has the reduced outcome `red τ`. -/
theorem red_spec {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {τ : (Hh → ℝ) × (Hh → ℝ)} (hy : ∀ h, 0 < τ.1 h)
    (hS : ∀ h, 0 < τ.2 h) {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R τ.1 τ.2 x) :
    Red R x = red θ K c π R τ := by
  have he : ∃ x, IsEq θ K c π R τ.1 τ.2 x := ⟨x, hx⟩
  unfold red
  rw [dif_pos he]
  exact red_eq hθ hπ hR hy hS hx (Classical.choose_spec he)

/-- The equilibrium conditions without the strict positivity parts, each as `∀ i, f_i ∈ closed set`. -/
def Cond (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ)
    (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) : Prop :=
  (∀ i : Hh × J, p.2.2.2 i.1 i.2 ∈ Ici (0 : ℝ)) ∧
  (∀ j : J, K j - ∑ h, p.2.2.2 h j ∈ Ici (0 : ℝ)) ∧
  (∀ i : Hh × J, p.2.2.1 i.2 - resvY (π i.1) R (p.2.1 i.1) (p.1.1 i.1) (p.2.2.2 i.1) i.2 ∈ Ici (0 : ℝ)) ∧
  (∀ i : Hh × J, p.2.2.2 i.1 i.2 * (p.2.2.1 i.2 - resvY (π i.1) R (p.2.1 i.1) (p.1.1 i.1) (p.2.2.2 i.1) i.2)
      ∈ ({0} : Set ℝ)) ∧
  (∀ j : J, ∑ h, p.2.2.2 h j - supplyC (θ j) (K j) (c j) (p.2.2.1 j) ∈ ({0} : Set ℝ)) ∧
  (∀ h : Hh, ∑ j, p.2.2.1 j * p.2.2.2 h j - p.1.2 h ∈ ({0} : Set ℝ))

/-- (ii) On positive weights and prices, `Cond` is exactly `IsEq`. -/
theorem cond_iff {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ}
    {p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))}
    (hw : ∀ h, 0 < p.2.1 h) (hq : ∀ j, 0 < p.2.2.1 j) :
    Cond θ K c π R p ↔ IsEq θ K c π R p.1.1 p.1.2 p.2 := by
  simp only [Cond, mem_Ici, mem_singleton_iff, sub_nonneg, sub_eq_zero]
  constructor
  · rintro ⟨hu, hK, hle, hsl, hcl, hb⟩
    refine ⟨hw, ⟨fun h j => hu (h, j), hK⟩, hq, fun h j => hle (h, j), fun h j hp => ?_, hcl, hb⟩
    have h0 := hsl (h, j)
    exact ((slack_iff (hu (h, j)) (hle (h, j))).2 (by simpa [sub_eq_zero] using h0)) hp
  · rintro ⟨-, ⟨hu, hK⟩, -, hle, heq, hcl, hb⟩
    refine ⟨fun i => hu i.1 i.2, hK, fun i => hle i.1 i.2, fun i => ?_, hcl, hb⟩
    have := (slack_iff (hu i.1 i.2) (hle i.1 i.2)).1 (heq i.1 i.2)
    simpa [sub_eq_zero] using this

/-- A finite family of closed conditions, each continuous on a closed set. -/
theorem closed_on {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {s : Set Z} (hs : IsClosed s)
    {f : ι → Z → ℝ} {t : Set ℝ} (ht : IsClosed t) (hf : ∀ i, ContinuousOn (f i) s) :
    IsClosed (s ∩ {p | ∀ i, f i p ∈ t}) := by
  have e : s ∩ {p | ∀ i, f i p ∈ t} = s ∩ ⋂ i, (s ∩ f i ⁻¹' t) := by
    ext p
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, fun i => ⟨hp, h i⟩⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, fun i => (h i).2⟩
  rw [e]
  exact hs.inter (isClosed_iInter fun i => (hf i).preimage_isClosed_of_isClosed hs ht)

/-- Reservation prices are continuous where reserve income is positive and holdings nonnegative. -/
theorem resv_contOn {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    {s0 : Set (((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)))}
    (hs : ∀ p ∈ s0, (∀ h, 0 < p.1.1 h) ∧ ∀ h j, 0 ≤ p.2.2.2 h j) (h : Hh) (j : J) :
    ContinuousOn (fun p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)) =>
      resvY (π h) R (p.2.1 h) (p.1.1 h) (p.2.2.2 h) j) s0 := by
  unfold resvY
  refine ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum _ fun s _ => ?_)
  refine ContinuousOn.div (by fun_prop) (by unfold W; fun_prop) fun p hp => ?_
  have h1 := W_nonneg hR ((hs p hp).2 h) s
  have h2 := (hs p hp).1 h
  exact (by linarith : (0 : ℝ) < W R (p.2.2.2 h) s + p.1.1 h).ne'

#print axioms ReducedGraph.red_continuous
#print axioms ReducedGraph.red_eq
#print axioms ReducedGraph.red_spec
#print axioms ReducedGraph.cond_iff
#print axioms ReducedGraph.closed_on
#print axioms ReducedGraph.resv_contOn

end ReducedGraph

end
