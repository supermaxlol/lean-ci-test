import LaterAssembly
import ReducedJoint

/-! Stage 800 (draft, part 6): later-date claims priced forward when the date primitives depend on the state (G2).

Fix the issue menu `A`, and let the date primitives `P X ξ m` (supply slopes, capacities, costs, beliefs-weighted
probabilities, payoffs) depend on installed capacity `X` and beliefs `m`, continuously on admissible states.

(i)   `gnext_eq`: on admissible states the gated next state is an explicit function `Fx` of the state and of the
      reduced equilibrium.
(ii)  `Fx_cont`: `Fx` is continuous on admissible states (part 5 supplies joint continuity of the reduced equilibrium
      in the primitives).
(iii) `date_cont`: the hypothesis `hT` of 799's `later_forward` holds.
(iv)  `later_joint`: later-date fund claims are priced by 795 (iii) forward valuation. -/
noncomputable section
open scoped BigOperators
open Set Finset Topology
open scoped Classical

namespace LaterJoint
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster FundedCycle
  FundedReturn ReducedGraph LaterAssembly

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The primitives of a date setup. -/
def prm {A : Finset J} (Q : RSetup Sx A Hh) : ReducedJoint.Pm Sx A Hh := (Q.θ, Q.K, Q.c, Q.π, Q.R)

omit [Fintype J] in
theorem prm_ok {A : Finset J} (Q : RSetup Sx A Hh) : ReducedJoint.POk (prm Q) :=
  ⟨Q.hθ, Q.hK, Q.hπ, Q.hπ1, Q.hR, Q.hpay⟩

/-- The reduced equilibrium at a state. -/
def zr (A : Finset J) (P : (J → ℝ) → Ξ → (J → ℝ) → RSetup Sx A Hh) (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (a : Ξ) :
    (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) :=
  red (P p.1.2.1 a p.1.2.2).θ (P p.1.2.1 a p.1.2.2).K (P p.1.2.1 a p.1.2.2).c (P p.1.2.1 a p.1.2.2).π (P p.1.2.1 a p.1.2.2).R (yF r p.2, p.1.1)

/-- The next state, written through the reduced equilibrium. -/
def Fx (A : Finset J) (P : (J → ℝ) → Ξ → (J → ℝ) → RSetup Sx A Hh) (r : Rules Sx J Hh Ξ) (g : FSt Hh J → Ξ → J → ℝ)
    (p : FSt Hh J) (a : Ξ) (b : Sx) : FSt Hh J :=
  ((nS r p a b (fun k => (zr A P r p a).2.1 k b) (volV A (zr A P r p a).2.2),
    carry r.F r.dS b (zr A P r p a).2.2,
    fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (P p.1.2.1 a p.1.2.2).R p.1.2.2 b) j),
   nB r p a b (fun k => (zr A P r p a).2.1 k b) (volV A (zr A P r p a).2.2)
     + ∑ i : A, g p a i * (P p.1.2.1 a p.1.2.2).R b i * (zr A P r p a).2.2 i)

variable {A : Finset J} {P : (J → ℝ) → Ξ → (J → ℝ) → RSetup Sx A Hh} {r : Rules Sx J Hh Ξ} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype J] in
/-- (ii) The gated next state is `Fx`. -/
theorem gnext_eq [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r) {p : FSt Hh J} (hp : FOk p) (a : Ξ) (b : Sx) :
    GatedPath.gnext (RStep (fun _ => A) (P) r g) p a b = Fx A P r g p a b := by
  obtain ⟨p', hs⟩ := rstep_exists (Av := fun _ => A) (g := g) (fun _ => hA) (P) hr hp a b
  have e := rstep_unique hr hp (GatedPath.gnext_spec ⟨p', hs⟩) hs
  rw [e]
  obtain ⟨x, hx, rfl⟩ := hs
  have hz := red_spec (P p.1.2.1 a p.1.2.2).hθ (P p.1.2.1 a p.1.2.2).hπ (P p.1.2.1 a p.1.2.2).hR (τ := (yF r p.2, p.1.1)) (yF_pos hr hp.2) hp.1.1 hx
  unfold Fx zr
  rw [← hz]
  rfl

omit [Fintype J] in
/-- (iii) `Fx` is continuous on admissible states. -/
theorem Fx_cont [Nonempty Sx] [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r)
    (hP : ∀ a, ContinuousOn (fun p : FSt Hh J => prm (P p.1.2.1 a p.1.2.2)) {p | FOk p})
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p}) (a : Ξ) (b : Sx) :
    ContinuousOn (fun p => Fx A P r g p a b) {p | FOk p} := by
  have : Nonempty A := hA.to_subtype
  set S := {p : FSt Hh J | FOk p}
  have hz : ContinuousOn (fun p => zr A P r p a) S := by
    have hm : ContinuousOn (fun p : FSt Hh J =>
        ((prm (P p.1.2.1 a p.1.2.2), (yF r p.2, p.1.1)) : ReducedJoint.Zp Sx A Hh)) S :=
      (hP a).prodMk (Continuous.continuousOn (by unfold yF; fun_prop))
    exact (ReducedJoint.joint_cont (Sx := Sx) (J := A) (Hh := Hh)).comp hm
      (fun p hp => ⟨prm_ok _, yF_pos hr hp.2, hp.1.1⟩)
  have hRc : ∀ s i, ContinuousOn (fun p : FSt Hh J => (P p.1.2.1 a p.1.2.2).R s i) S := fun s i =>
    (by fun_prop : Continuous fun m : ReducedJoint.Pm Sx A Hh => m.2.2.2.2 s i).comp_continuousOn (hP a)
  have hW : ∀ k, ContinuousOn (fun p => (zr A P r p a).2.1 k b) S := fun k =>
    (by fun_prop : Continuous fun z : (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) => z.2.1 k b).comp_continuousOn hz
  have hV : ∀ i, ContinuousOn (fun p => (zr A P r p a).2.2 i) S := fun i =>
    (by fun_prop : Continuous fun z : (Hh → ℝ) × (Hh → Sx → ℝ) × (A → ℝ) => z.2.2 i).comp_continuousOn hz
  have hWv : ContinuousOn (fun p => fun k => (zr A P r p a).2.1 k b) S := continuousOn_pi.2 hW
  have hvol : ContinuousOn (fun p => volV A (zr A P r p a).2.2) S := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ A
    · simp only [volV, dite_eq_left hj]; exact hV _
    · simp only [volV, dite_eq_right hj]; exact continuousOn_const
  have hmap : ContinuousOn (fun p => (p, (fun k => (zr A P r p a).2.1 k b), volV A (zr A P r p a).2.2)) S :=
    continuousOn_id.prodMk (hWv.prodMk hvol)
  have hmt : MapsTo (fun p => (p, (fun k => (zr A P r p a).2.1 k b), volV A (zr A P r p a).2.2)) S
      (S ×ˢ univ) := fun p hp => ⟨hp, mem_univ _⟩
  have hI : ∀ h, ContinuousOn (fun p => r.Inc p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2) h) S := fun h => (hInc a b h).comp hmap hmt
  have hAd : ∀ h, ContinuousOn (fun p => r.adm p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2) h) S := fun h => (hadm a b h).comp hmap hmt
  have hcap : ContinuousOn (fun p : FSt Hh J => cap r p.2) S :=
    Continuous.continuousOn (by unfold cap; fun_prop)
  have hcl : ∀ h, ContinuousOn (fun p => cl r p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2) h) S := fun h =>
    pay_contOn (a := fun p => r.adm p a b (fun k => (zr A P r p a).2.1 k b) (volV A (zr A P r p a).2.2))
      hAd hcap (fun p _ h => hr.hA _ _ _ _ _ h) (fun p hp => cap_nonneg hr hp.2) h
  have hyF : ∀ h, ContinuousOn (fun p : FSt Hh J => yF r p.2 h) S := fun h =>
    Continuous.continuousOn (by unfold yF; fun_prop)
  have hres : ∀ h, ContinuousOn (fun p => res r p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2) h) S := fun h => ((hI h).add (hyF h)).add (hcl h)
  have hnS : ContinuousOn (fun p => nS r p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2)) S :=
    continuousOn_pi.2 fun h => (hLam a b).mul (continuousOn_const.mul (hres h))
  have hcarry : ContinuousOn (fun p => carry r.F r.dS b (zr A P r p a).2.2) S := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ A
    · simp only [carry, dite_eq_left hj]; exact continuousOn_const.mul (hV _)
    · simp only [carry, dite_eq_right hj]; exact continuousOn_const
  have hupd : ContinuousOn (fun p : FSt Hh J =>
      fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (P p.1.2.1 a p.1.2.2).R p.1.2.2 b) j) S := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ A
    · simp only [EffortLearning.upd, MasterLoop.obs, dite_eq_left hj]
      exact (Continuous.continuousOn (by fun_prop)).add (continuousOn_const.mul (hRc b ⟨j, hj⟩))
    · simp only [EffortLearning.upd, MasterLoop.obs, dite_eq_right hj]
      exact Continuous.continuousOn (by fun_prop)
  have hnB : ContinuousOn (fun p => nB r p a b (fun k => (zr A P r p a).2.1 k b)
      (volV A (zr A P r p a).2.2)) S :=
    ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).sub
      (continuousOn_finsetSum _ fun h _ => hcl h)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun h _ => hres h))
  have hdiv : ContinuousOn (fun p => ∑ i : A, g p a i * (P p.1.2.1 a p.1.2.2).R b i * (zr A P r p a).2.2 i) S :=
    continuousOn_finsetSum _ fun i _ => ((hg a i).mul (hRc b i)).mul (hV i)
  exact (hnS.prodMk (hcarry.prodMk hupd)).prodMk (hnB.add hdiv)

omit [Fintype J] in
/-- (iv) The date map is continuous on admissible states: 799's `hT`. -/
theorem date_cont [Nonempty Sx] [Nonempty Hh] (hA : A.Nonempty) (hr : Ok r)
    (hP : ∀ a, ContinuousOn (fun p : FSt Hh J => prm (P p.1.2.1 a p.1.2.2)) {p | FOk p})
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p}) :
    ∀ a b, ContinuousOn (fun p => GatedPath.gnext (RStep (fun _ => A) (P) r g) p a b)
      {p | FOk p} := fun a b =>
  (Fx_cont hA hr hP hLam hInc hadm hg a b).congr fun _ hp => gnext_eq hA hr hp a b

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation in
/-- (v) Later-date fund claims are priced forward (795 (iii)) with state-dependent primitives. -/
theorem later_joint [Nonempty Sx] [Nonempty Hh] {I S : Type*} [Fintype I] [Fintype S]
    {Pl : Plan} {E : Economy I S} (hA : A.Nonempty) (hr : Ok r)
    {Ib gb Rb Kb B0 β : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (hB0 : 0 ≤ B0)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hIb : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ m s j, (P X ξ m).R s j ≤ Rb) (hKu : ∀ X ξ m j, (P X ξ m).K j ≤ Kb)
    (hP : ∀ a, ContinuousOn (fun p : FSt Hh J => prm (P p.1.2.1 a p.1.2.2)) {p | FOk p})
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
        r.ρ * (GatedPath.gpath (RStep (fun _ => A) (P) r g) (fun _ a b => c a b)
          (φ a s) (ξ s) (σ s) t).2 / supply Pl)) V q a :=
  LaterClaims.later_forward (Av := fun _ => A) (fun _ => hA) (P) hr hgb hRb hKb hB0 hβ0 hβ1
    hg0 hgu hIb hRu hKu c
    (date_cont hA hr hP hLam hInc hadm hg) φ hφ hφok hφB ξ σ hAd

#print axioms LaterJoint.gnext_eq
#print axioms LaterJoint.Fx_cont
#print axioms LaterJoint.date_cont
#print axioms LaterJoint.later_joint

end LaterJoint

end
