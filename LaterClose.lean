import LaterJoint

/-! Stage 800 (draft, part 7): the three remaining later-date items.

(i)   `menu_const`: a menu that is locally constant in installed capacity is constant on all admissible
      capacities (`X ≥ 0` is convex, hence connected). So G2's "menu locally constant in capacity" is the fixed-menu
      case already covered by `LaterJoint.later_joint`.
(ii)  `cert_breaks` (NEGATIVE): with a certificate that reads the state, the gated path can be discontinuous in the
      initial state, even when the date map is continuous and the certified set is closed. So 799 (i) cannot be
      extended to state-dependent certificates without further conditions.
(iii) `unit_forward`: a claim to ONE unit of an issue, paying that issue's date dividend per unit, is priced forward
      by 795 (iii) along the gated path, with state-dependent primitives. -/
noncomputable section
open scoped BigOperators
open Set Finset Topology Filter
open scoped Classical

namespace LaterClose
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster FundedCycle
  FundedReturn ReducedGraph LaterAssembly LaterJoint

/-- (i) A locally constant menu on admissible capacities is constant. -/
theorem menu_const {J α : Type*} [Fintype J] (Av : (J → ℝ) → α)
    (hloc : IsLocallyConstant (Set.domRestrict {X : J → ℝ | ∀ j, 0 ≤ X j} Av)) :
    ∃ A, ∀ X : J → ℝ, (∀ j, 0 ≤ X j) → Av X = A := by
  have hconv : Convex ℝ {X : J → ℝ | ∀ j, 0 ≤ X j} := by
    intro x hx y hy a b ha hb _ j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  have : PreconnectedSpace {X : J → ℝ | ∀ j, 0 ≤ X j} := Subtype.preconnectedSpace hconv.isPreconnected
  have : Nonempty α := ⟨Av 0⟩
  obtain ⟨A, hA⟩ := hloc.exists_eq_const
  exact ⟨A, fun X hX => congrFun hA ⟨X, hX⟩⟩

/-- A one-line date step: add one. -/
def stepR (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) : Prop := p' = p + 1

theorem gn (p : ℝ) (a b : Unit) : GatedPath.gnext stepR p a b = p + 1 :=
  GatedPath.gnext_spec (Step := stepR) ⟨p + 1, rfl⟩

/-- (ii) A state-dependent certificate breaks continuity of the gated path. -/
theorem cert_breaks :
    (∀ a b, Continuous fun p => GatedPath.gnext stepR p a b) ∧ IsClosed {p : ℝ | 0 ≤ p} ∧
      ¬ ContinuousAt (fun p0 => GatedPath.gpath stepR (fun p _ _ => 0 ≤ p) p0 (fun _ => ()) (fun _ => ()) 1) 0 := by
  have hf : ∀ p0 : ℝ, GatedPath.gpath stepR (fun p _ _ => 0 ≤ p) p0 (fun _ => ()) (fun _ => ()) 1 =
      if 0 ≤ p0 then p0 + 1 else p0 := by
    intro p0
    rw [GatedPath.gpath_succ]
    show (if 0 ≤ p0 then GatedPath.gnext stepR p0 () () else p0) = _
    rw [gn]
  refine ⟨fun a b => ?_, isClosed_le continuous_const continuous_id, fun hc => ?_⟩
  · have e : (fun p => GatedPath.gnext stepR p a b) = fun p => p + 1 := funext fun p => gn p a b
    rw [e]; fun_prop
  set f := fun p0 => GatedPath.gpath stepR (fun p _ _ => 0 ≤ p) p0 (fun _ => ()) (fun _ => ()) 1
  have h0 : f 0 = 1 := by simp only [f, hf, le_refl, ite_true, zero_add]
  have h1 : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 (f 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun p hp => ?_)
    have hp' : ¬ (0 ≤ p) := not_le.2 hp
    simp only [f, hf, hp', ite_false, id]
  have := tendsto_nhds_unique h1 h2
  rw [h0] at this
  exact one_ne_zero this

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The date dividend paid on one unit of issue `i`. -/
def udiv {A : Finset J} (P : (J → ℝ) → Ξ → (J → ℝ) → RSetup Sx A Hh) (g : FSt Hh J → Ξ → J → ℝ)
    (p : FSt Hh J) (a : Ξ) (b : Sx) (i : A) : ℝ :=
  g p a i * (P p.1.2.1 a p.1.2.2).R b i

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation in
omit [Fintype J] in
/-- (iii) A one-unit issue claim is priced forward with state-dependent primitives. -/
theorem unit_forward [Nonempty Sx] [Nonempty Hh] {I S : Type*} [Fintype I] [Fintype S]
    {Pl : Plan} {E : Economy I S} {A : Finset J} {P : (J → ℝ) → Ξ → (J → ℝ) → RSetup Sx A Hh}
    {r : Rules Sx J Hh Ξ} {g : FSt Hh J → Ξ → J → ℝ} (hA : A.Nonempty) (hr : Ok r)
    {gb Rb β : ℝ} (hgb : 0 ≤ gb) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hRu : ∀ X ξ m s j, (P X ξ m).R s j ≤ Rb)
    (hP : ∀ a, ContinuousOn (fun p : FSt Hh J => prm (P p.1.2.1 a p.1.2.2)) {p | FOk p})
    (hLam : ∀ a b, ContinuousOn (fun p => r.Lam p a b) {p | FOk p})
    (hInc : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.Inc z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hadm : ∀ a b h, ContinuousOn (fun z : FSt Hh J × (Hh → ℝ) × (J → ℝ) => r.adm z.1 a b z.2.1 z.2.2 h)
      ({p | FOk p} ×ˢ univ))
    (hg : ∀ a j, ContinuousOn (fun p => g p a j) {p | FOk p})
    (c : Ξ → Sx → Prop)
    (φ : (I → ℝ) → S → FSt Hh J) (hφ : ∀ s, Continuous fun a => φ a s) (hφok : ∀ a s, FOk (φ a s))
    (ξ : S → ℕ → Ξ) (σ : S → ℕ → Sx) (i : A) (hRb : 0 ≤ Rb)
    (hAd : ForwardFormation.Admits Pl E (gb * Rb / (1 - β))) :
    ∃ V q a, ForwardFormation.Forward Pl E (gb * Rb / (1 - β))
      (ForwardFormation.pv β (fun t a s =>
        udiv P g (GatedPath.gpath (RStep (fun _ => A) P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t)
          (ξ s t) (σ s t) i)) V q a := by
  have hU : ∀ p ∈ {p : FSt Hh J | FOk p}, ∀ a b,
      GatedPath.gnext (RStep (fun _ => A) P r g) p a b ∈ {p | FOk p} :=
    fun p hp a b => rstep_pos hr hg0 hp
      (GatedPath.gnext_spec (rstep_exists (Av := fun _ => A) (fun _ => hA) P hr hp a b))
  have hT := LaterJoint.date_cont hA hr hP hLam hInc hadm hg
  refine ForwardFormation.forward_exists_stream hβ0 hβ1 (mul_nonneg hgb hRb) hAd
    (fun t a s => ⟨?_, ?_⟩) (fun t s => ?_)
  · exact mul_nonneg (hg0 _ _ _) ((P _ _ _).hR _ _)
  · exact mul_le_mul (hgu _ _ _) (hRu _ _ _ _ _) ((P _ _ _).hR _ _) hgb
  · obtain ⟨hc, hm⟩ := LaterClaims.gpath_cont (ξ := ξ s) (σ := σ s) (c := c) hU hT t
    have hpc : Continuous fun a =>
        GatedPath.gpath (RStep (fun _ => A) P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t :=
      hc.comp_continuous (hφ s) (fun a => hφok a s)
    have hu : ContinuousOn (fun p : FSt Hh J => udiv P g p (ξ s t) (σ s t) i) {p | FOk p} := by
      unfold udiv
      exact (hg (ξ s t) i).mul ((by fun_prop : Continuous fun m : ReducedJoint.Pm Sx A Hh =>
        m.2.2.2.2 (σ s t) i).comp_continuousOn (hP (ξ s t)))
    exact hu.comp_continuous hpc (fun a => hm _ (hφok a s))

#print axioms LaterClose.menu_const
#print axioms LaterClose.cert_breaks
#print axioms LaterClose.unit_forward

end LaterClose

end
