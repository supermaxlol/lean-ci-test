import LaterClaims
import ReducedBox

/-! Stage 800 (draft, part 4): later-date claims priced forward with a fixed date technology (G2).

Fix the issue menu `A` and let each date's primitives depend only on the shock, `P X ξ m = Q ξ` (a fixed date
technology: installed capacity and beliefs are carried, but do not feed back into the next date's primitives).

(i)   `pay_contOn`: pro-rata claims payment is continuous wherever claims and the cap are nonnegative, also where
      total claims vanish.
(ii)  `gnext_eq`: on admissible states the gated next state is an explicit function `Fx` of the state and of the
      reduced equilibrium `red (yF, S)` (part 2).
(iii) `Fx_cont`: `Fx` is continuous on admissible states, given continuous retention, income, admitted claims and
      dividend rules (part 3 supplies continuity of `red`).
(iv)  `date_cont`: the hypothesis `hT` of 799's `later_forward` holds.
(v)   `later_fixed`: later-date fund claims are priced by 795 (iii) forward valuation. -/
noncomputable section
open scoped BigOperators
open Set Finset Topology
open scoped Classical

namespace LaterAssembly
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster FundedCycle
  FundedReturn ReducedGraph

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Pro-rata payment is continuous on nonnegative claims and cap. -/
theorem pay_contOn {X : Type*} [TopologicalSpace X] {s : Set X} {a : X → Hh → ℝ} {c : X → ℝ}
    (ha : ∀ h, ContinuousOn (fun x => a x h) s) (hc : ContinuousOn c s)
    (ha0 : ∀ x ∈ s, ∀ h, 0 ≤ a x h) (hc0 : ∀ x ∈ s, 0 ≤ c x) (h : Hh) :
    ContinuousOn (fun x => pay (a x) (c x) h) s := by
  intro x0 hx
  have hsum : ContinuousOn (fun x => ∑ k, a x k) s := continuousOn_finsetSum _ fun k _ => ha k
  by_cases h0 : ∑ k, a x0 k = 0
  · have hz : a x0 h = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha0 x0 hx k)).1 h0 h (mem_univ h)
    have hp0 : pay (a x0) (c x0) h = 0 := by unfold pay; rw [hz, zero_mul]
    show Filter.Tendsto (fun x => pay (a x) (c x) h) (𝓝[s] x0) (𝓝 (pay (a x0) (c x0) h))
    rw [hp0]
    refine squeeze_zero' (g := fun x => a x h) (eventually_nhdsWithin_of_forall fun x hx' => ?_)
      (eventually_nhdsWithin_of_forall fun x hx' => ?_) ?_
    · unfold pay
      exact mul_nonneg (ha0 x hx' h)
        (le_min zero_le_one (div_nonneg (hc0 x hx') (sum_nonneg fun k _ => ha0 x hx' k)))
    · unfold pay
      exact mul_le_of_le_one_right (ha0 x hx' h) (min_le_left _ _)
    · have := ha h x0 hx
      rw [ContinuousWithinAt, hz] at this
      exact this
  · unfold pay
    exact (ha h x0 hx).mul (tendsto_const_nhds.min ((hc x0 hx).div (hsum x0 hx) h0))

/-- The reduced equilibrium at a state. -/
def zr (A : Finset J) (Q : Ξ → RSetup Sx A Hh) (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (a : Ξ) :
    (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) :=
  red (Q a).θ (Q a).K (Q a).c (Q a).π (Q a).R (yF r p.2, p.1.1)

/-- Issue volumes extended by zero. -/
def volV (A : Finset J) (V : A → ℝ) (j : J) : ℝ := if hj : j ∈ A then V ⟨j, hj⟩ else 0

/-- The next state, written through the reduced equilibrium. -/
def Fx (A : Finset J) (Q : Ξ → RSetup Sx A Hh) (r : Rules Sx J Hh Ξ) (g : FSt Hh J → Ξ → J → ℝ)
    (p : FSt Hh J) (a : Ξ) (b : Sx) : FSt Hh J :=
  ((nS r p a b (fun k => (zr A Q r p a).2.1 k b) (volV A (zr A Q r p a).2.2),
    carry r.F r.dS b (zr A Q r p a).2.2,
    fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (Q a).R p.1.2.2 b) j),
   nB r p a b (fun k => (zr A Q r p a).2.1 k b) (volV A (zr A Q r p a).2.2)
     + ∑ i : A, g p a i * (Q a).R b i * (zr A Q r p a).2.2 i)

variable {A : Finset J} {Q : Ξ → RSetup Sx A Hh} {r : Rules Sx J Hh Ξ} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype J] in
/-- (ii) The gated next state is `Fx`. -/
theorem gnext_eq [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r) {p : FSt Hh J} (hp : FOk p) (a : Ξ) (b : Sx) :
    GatedPath.gnext (RStep (fun _ => A) (fun _ ξ _ => Q ξ) r g) p a b = Fx A Q r g p a b := by
  obtain ⟨p', hs⟩ := rstep_exists (Av := fun _ => A) (g := g) (fun _ => hA) (fun _ ξ _ => Q ξ) hr hp a b
  have e := rstep_unique hr hp (GatedPath.gnext_spec ⟨p', hs⟩) hs
  rw [e]
  obtain ⟨x, hx, rfl⟩ := hs
  have hz := red_spec (Q a).hθ (Q a).hπ (Q a).hR (τ := (yF r p.2, p.1.1)) (yF_pos hr hp.2) hp.1.1 hx
  unfold Fx zr
  rw [← hz]
  rfl

omit [Fintype J] in
/-- (iii) `Fx` is continuous on admissible states. -/
theorem Fx_cont [Nonempty Sx] [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r)
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p}) (a : Ξ) (b : Sx) :
    ContinuousOn (fun p => Fx A Q r g p a b) {p | FOk p} := by
  have : Nonempty A := hA.to_subtype
  set S := {p : FSt Hh J | FOk p}
  have hz : ContinuousOn (fun p => zr A Q r p a) S :=
    (ReducedBox.reduced_cont (c := (Q a).c) (Q a).hθ (Q a).hK (Q a).hπ (Q a).hπ1 (Q a).hR (Q a).hpay).comp
      (f := fun p : FSt Hh J => (yF r p.2, p.1.1)) (Continuous.continuousOn (by unfold yF; fun_prop))
      (fun p hp => ⟨yF_pos hr hp.2, hp.1.1⟩)
  have hW : ∀ k, ContinuousOn (fun p => (zr A Q r p a).2.1 k b) S := fun k =>
    (by fun_prop : Continuous fun z : (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) => z.2.1 k b).comp_continuousOn hz
  have hV : ∀ i, ContinuousOn (fun p => (zr A Q r p a).2.2 i) S := fun i =>
    (by fun_prop : Continuous fun z : (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) => z.2.2 i).comp_continuousOn hz
  have hWv : ContinuousOn (fun p => fun k => (zr A Q r p a).2.1 k b) S := continuousOn_pi.2 hW
  have hvol : ContinuousOn (fun p => volV A (zr A Q r p a).2.2) S := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ A
    · simp only [volV, dite_eq_left hj]; exact hV _
    · simp only [volV, dite_eq_right hj]; exact continuousOn_const
  have hmap : ContinuousOn (fun p => (p, (fun k => (zr A Q r p a).2.1 k b), volV A (zr A Q r p a).2.2)) S :=
    continuousOn_id.prodMk (hWv.prodMk hvol)
  have hmt : MapsTo (fun p => (p, (fun k => (zr A Q r p a).2.1 k b), volV A (zr A Q r p a).2.2)) S
      (S ×ˢ univ) := fun p hp => ⟨hp, mem_univ _⟩
  have hI : ∀ h, ContinuousOn (fun p => r.Inc p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2) h) S := fun h => (hInc a b h).comp hmap hmt
  have hAd : ∀ h, ContinuousOn (fun p => r.adm p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2) h) S := fun h => (hadm a b h).comp hmap hmt
  have hcap : ContinuousOn (fun p : FSt Hh J => cap r p.2) S :=
    Continuous.continuousOn (by unfold cap; fun_prop)
  have hcl : ∀ h, ContinuousOn (fun p => cl r p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2) h) S := fun h =>
    pay_contOn (a := fun p => r.adm p a b (fun k => (zr A Q r p a).2.1 k b) (volV A (zr A Q r p a).2.2))
      hAd hcap (fun p _ h => hr.hA _ _ _ _ _ h) (fun p hp => cap_nonneg hr hp.2) h
  have hyF : ∀ h, ContinuousOn (fun p : FSt Hh J => yF r p.2 h) S := fun h =>
    Continuous.continuousOn (by unfold yF; fun_prop)
  have hres : ∀ h, ContinuousOn (fun p => res r p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2) h) S := fun h => ((hI h).add (hyF h)).add (hcl h)
  have hnS : ContinuousOn (fun p => nS r p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2)) S :=
    continuousOn_pi.2 fun h => (hLam a b).mul (continuousOn_const.mul (hres h))
  have hcarry : ContinuousOn (fun p => carry r.F r.dS b (zr A Q r p a).2.2) S := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ A
    · simp only [carry, dite_eq_left hj]; exact continuousOn_const.mul (hV _)
    · simp only [carry, dite_eq_right hj]; exact continuousOn_const
  have hupd : ContinuousOn (fun p : FSt Hh J =>
      fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (Q a).R p.1.2.2 b) j) S := by
    refine continuousOn_pi.2 fun j => Continuous.continuousOn ?_
    by_cases hj : j ∈ A
    · simp only [EffortLearning.upd, MasterLoop.obs, dite_eq_left hj]; fun_prop
    · simp only [EffortLearning.upd, MasterLoop.obs, dite_eq_right hj]; fun_prop
  have hnB : ContinuousOn (fun p => nB r p a b (fun k => (zr A Q r p a).2.1 k b)
      (volV A (zr A Q r p a).2.2)) S :=
    ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).sub
      (continuousOn_finsetSum _ fun h _ => hcl h)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun h _ => hres h))
  have hdiv : ContinuousOn (fun p => ∑ i : A, g p a i * (Q a).R b i * (zr A Q r p a).2.2 i) S :=
    continuousOn_finsetSum _ fun i _ => ((hg a i).mul continuousOn_const).mul (hV i)
  exact (hnS.prodMk (hcarry.prodMk hupd)).prodMk (hnB.add hdiv)

omit [Fintype J] in
/-- (iv) The date map is continuous on admissible states: 799's `hT`. -/
theorem date_cont [Nonempty Sx] [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r)
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p}) :
    ∀ a b, ContinuousOn (fun p => GatedPath.gnext (RStep (fun _ => A) (fun _ ξ _ => Q ξ) r g) p a b)
      {p | FOk p} := fun a b =>
  (Fx_cont hA hr hLam hInc hadm hg a b).congr fun _ hp => gnext_eq hA hr hp a b

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation in
/-- (v) Later-date fund claims are priced forward (795 (iii)) under a fixed date technology. -/
theorem later_fixed [Nonempty Sx] [Nonempty Hh] {I S : Type*} [Fintype I] [Fintype S]
    {Pl : Plan} {E : Economy I S} (hA : A.Nonempty) (hr : Ok r)
    {Ib gb Rb Kb B0 β : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (hB0 : 0 ≤ B0)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hIb : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ ξ s j, (Q ξ).R s j ≤ Rb) (hKu : ∀ ξ j, (Q ξ).K j ≤ Kb)
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p})
    (c : Ξ → Sx → Prop)
    (φ : (I → ℝ) → S → FSt Hh J) (hφ : ∀ s, Continuous fun a => φ a s) (hφok : ∀ a s, FOk (φ a s))
    (hφB : ∀ a s, (φ a s).2 ≤ B0) (ξ : S → ℕ → Ξ) (σ : S → ℕ → Sx)
    (hAd : ForwardFormation.Admits Pl E
      (r.ρ * max B0 (LaterClaims.Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))) :
    ∃ V q a, ForwardFormation.Forward Pl E
      (r.ρ * max B0 (LaterClaims.Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))
      (ForwardFormation.pv β (fun t a s =>
        r.ρ * (GatedPath.gpath (RStep (fun _ => A) (fun _ ξ _ => Q ξ) r g) (fun _ a b => c a b)
          (φ a s) (ξ s) (σ s) t).2 / supply Pl)) V q a :=
  LaterClaims.later_forward (Av := fun _ => A) (fun _ => hA) (fun _ ξ _ => Q ξ) hr hgb hRb hKb hB0 hβ0 hβ1
    hg0 hgu hIb (fun _ ξ _ s j => hRu ξ s j) (fun _ ξ _ j => hKu ξ j) c
    (date_cont hA hr hLam hInc hadm hg) φ hφ hφok hφB ξ σ hAd

#print axioms LaterAssembly.pay_contOn
#print axioms LaterAssembly.gnext_eq
#print axioms LaterAssembly.Fx_cont
#print axioms LaterAssembly.date_cont
#print axioms LaterAssembly.later_fixed

end LaterAssembly

end
