import StationaryShares
import Mathlib.Probability.Independence.InfinitePi

/-! Stage 613: the backward limit of stage 612 has a stationary law, with i.i.d. states, in Lean.

States are i.i.d. with law `ν`: the state sequence `ω : ℕ → A` has law `μ = infinitePi (fun _ ↦ ν)`. Write
`Φ (a, z) = next z (g a) (e a)` for one share step, assumed jointly measurable (true for instance when `A` is countable
with the discrete σ-algebra, or when `g`, `e` are continuous).

(i)   `shift_preserves`: `μ.map shift = μ` (Mathlib's `map_infinitePi_infinitePi_of_inj` with `Nat.succ`).
(ii)  `head_indep_shift`: `ω 0` is independent of `shift ω` under `μ` (`iIndepFun.indepFun_set` for the disjoint
      index sets `{0}` and `{n | 0 < n}`).
(iii) `Z_measurable`, `Zlim_measurable'`: the backward iterates and their limit are measurable.
(iv)  `stationary`: with `π = μ.map Zlim`, `π = (ν ⊗ π).map Φ`. That is, if the shares have law `π` and the next
      state is drawn from `ν` independently, the next shares again have law `π`: `π` is a stationary law of the
      share chain.

This closes the product-measure step left on paper in stage 612. Uniqueness of the stationary law and convergence in
law from every start follow on paper from 612's `Z_close` (coupling); they are not in Lean.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace StationaryLaw
open ShareDynamics StationaryShares

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [MeasurableSpace A]

theorem measurable_shift : Measurable (shift : (ℕ → A) → (ℕ → A)) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)

variable (ν : Measure A) [IsProbabilityMeasure ν]

/-- (i) Shifting an i.i.d. sequence leaves its law unchanged. -/
theorem shift_preserves :
    (Measure.infinitePi fun _ : ℕ => ν).map shift = Measure.infinitePi fun _ : ℕ => ν :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) Nat.succ_injective

/-- (ii) The first state is independent of the rest. -/
theorem head_indep_shift :
    IndepFun (fun ω : ℕ → A => ω 0) shift (Measure.infinitePi fun _ : ℕ => ν) := by
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → A) => ω i) (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id
  have hd : Disjoint ({0} : Set ℕ) {n | 0 < n} :=
    Set.disjoint_left.2 fun n hn hn' => by
      simp only [Set.mem_singleton_iff] at hn
      simp only [Set.mem_ofPred_eq] at hn'
      omega
  have hset := hi.indepFun_set {0} {n | 0 < n} hd fun i => measurable_pi_apply i
  have hφ : Measurable fun v : ({0} : Set ℕ) → A => v ⟨0, rfl⟩ := measurable_pi_apply _
  have hψ : Measurable fun (v : {n : ℕ | 0 < n} → A) (n : ℕ) => v ⟨n + 1, Nat.succ_pos n⟩ :=
    measurable_pi_iff.2 fun n => measurable_pi_apply _
  exact hset.comp hφ hψ

variable {g e : A → H → ℝ}

/-- One share step as a map of (state, shares). -/
def Φ (g e : A → H → ℝ) (p : A × (H → ℝ)) : H → ℝ := next p.2 (g p.1) (e p.1)

omit [Nonempty H] in
/-- (iii) The backward iterates are measurable in the state sequence. -/
theorem Z_measurable (hΦ : Measurable (Φ g e)) (x₀ : H → ℝ) :
    ∀ n, Measurable fun ω : ℕ → A => Z g e n ω x₀ := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : (fun ω : ℕ → A => Z g e (n + 1) ω x₀)
        = Φ g e ∘ fun ω => (ω 0, Z g e n (shift ω) x₀) := rfl
    rw [this]
    exact hΦ.comp ((measurable_pi_apply 0).prodMk (ih.comp measurable_shift))

/-- (iv) The law of the backward limit is stationary for the share chain. -/
theorem stationary {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] (hΦ : Measurable (Φ g e))
    {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) :
    (Measure.infinitePi fun _ : ℕ => ν).map (Zlim g e x₀)
      = (ν.prod ((Measure.infinitePi fun _ : ℕ => ν).map (Zlim g e x₀))).map (Φ g e) := by
  set μ := Measure.infinitePi fun _ : ℕ => ν with hμ
  have hZ : Measurable (Zlim g e x₀) := Zlim_measurable hb hxφ hx1 (Z_measurable hΦ x₀)
  have hZs : Measurable (Zlim g e x₀ ∘ shift) := hZ.comp measurable_shift
  have hm0 : Measurable fun ω : ℕ → A => ω 0 := measurable_pi_apply 0
  have hpair : Measurable fun ω : ℕ → A => (ω 0, (Zlim g e x₀ ∘ shift) ω) := hm0.prodMk hZs
  have hfix : Zlim g e x₀ = Φ g e ∘ fun ω : ℕ → A => (ω 0, (Zlim g e x₀ ∘ shift) ω) :=
    funext fun ω => Zlim_fixed hb hxφ hx1 ω
  have hind : IndepFun (fun ω : ℕ → A => ω 0) (Zlim g e x₀ ∘ shift) μ :=
    (head_indep_shift ν).comp measurable_id hZ
  calc μ.map (Zlim g e x₀)
      = μ.map (Φ g e ∘ fun ω : ℕ → A => (ω 0, (Zlim g e x₀ ∘ shift) ω)) := by
        conv_lhs => rw [hfix]
    _ = (μ.map fun ω : ℕ → A => (ω 0, (Zlim g e x₀ ∘ shift) ω)).map (Φ g e) :=
        (Measure.map_map hΦ hpair).symm
    _ = ((μ.map fun ω : ℕ → A => ω 0).prod (μ.map (Zlim g e x₀ ∘ shift))).map (Φ g e) := by
        rw [hind.map_prod_eq_prod_map_map hm0.aemeasurable hZs.aemeasurable]
    _ = (ν.prod (μ.map (Zlim g e x₀))).map (Φ g e) := by
        rw [hμ, Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0,
          law_shift measurable_shift hZ (shift_preserves ν)]

/-! ## Concrete witness and NEGATIVE

There are two households and two states.
The state law is the point mass at state `0`.
Returns and contributions are both `1` in every state.
So `Bounds` holds with `G = 1`, `ε = 1` and `D = 4`.
The starting shares are `1 / 2` and `1 / 2`.
Stages 614 and 615 reuse these objects. -/

/-- Witness returns. Every return is `1`. -/
def witnessG : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- Witness contributions. Every contribution is `1`. -/
def witnessE : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- Witness starting shares. Each share is `1 / 2`. -/
def witnessX0 : Fin 2 → ℝ := fun _ => 1 / 2

/-- A second share vector. The shares are `3 / 4` and `1 / 4`. -/
def witnessY : Fin 2 → ℝ := fun h => if h = 0 then 3 / 4 else 1 / 4

theorem witnessBounds : Bounds witnessG witnessE 1 1 4 where
  hg := fun _ _ => zero_le_one
  hgG := fun _ _ => le_refl 1
  hε := one_pos
  he := fun _ _ => le_refl 1
  hD := fun _ => by norm_num [witnessG, witnessE, Fin.sum_univ_two]

theorem measurable_phi_const (c d : ℝ) :
    Measurable (Φ (fun _ _ : Fin 2 => c) (fun _ _ => d)) := by
  unfold Φ ShareDynamics.next ShareDynamics.raw
  fun_prop

theorem measurableSet_witness_floor (c : ℝ) :
    MeasurableSet {y : Fin 2 → ℝ | (∀ h, c ≤ y h) ∧ ∑ k, y k = 1} := by
  have h1 : MeasurableSet (⋂ h : Fin 2, {y : Fin 2 → ℝ | c ≤ y h}) :=
    MeasurableSet.iInter fun h : Fin 2 =>
      measurableSet_le measurable_const (measurable_pi_apply h)
  have h2 : MeasurableSet {y : Fin 2 → ℝ | ∑ k, y k = 1} :=
    (by fun_prop : Measurable fun y : Fin 2 → ℝ => ∑ k, y k)
      (measurableSet_singleton (1 : ℝ))
  have hset : {y : Fin 2 → ℝ | (∀ h, c ≤ y h) ∧ ∑ k, y k = 1}
      = (⋂ h : Fin 2, {y : Fin 2 → ℝ | c ≤ y h}) ∩ {y : Fin 2 → ℝ | ∑ k, y k = 1} := by
    ext y
    simp [Set.mem_iInter]
  rw [hset]
  exact h1.inter h2

/-- Non-vacuity witness. Every hypothesis of `stationary` holds
for the concrete chain. The conclusion is the headline conclusion
for that chain. -/
theorem stationary_witness :
    (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
        (Zlim witnessG witnessE witnessX0)
      = ((Measure.dirac (0 : Fin 2)).prod
          ((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
            (Zlim witnessG witnessE witnessX0))).map (Φ witnessG witnessE) :=
  stationary (Measure.dirac (0 : Fin 2)) witnessBounds (measurable_phi_const 1 1)
    (fun h => by norm_num [witnessX0])
    (by norm_num [witnessX0, Fin.sum_univ_two])

/-- With returns `1` and contributions `0`, one share step does not move
shares that sum to `1`. -/
theorem next_witness_NEGATIVE {x : Fin 2 → ℝ} (hx1 : ∑ k, x k = 1) :
    next x (fun _ => 1) (fun _ => 0) = x := by
  funext h
  simp only [ShareDynamics.next, ShareDynamics.raw, mul_one, add_zero, hx1, div_one]

theorem Z_witness_NEGATIVE {x : Fin 2 → ℝ} (hx1 : ∑ k, x k = 1) (n : ℕ)
    (ω : ℕ → Fin 2) : Z witnessG (fun _ _ => 0) n ω x = x := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    show next (Z witnessG (fun _ _ => 0) n (shift ω) x) (witnessG (ω 0))
        ((fun _ _ => (0 : ℝ)) (ω 0)) = x
    rw [ih]
    exact next_witness_NEGATIVE hx1

theorem Zlim_witness_NEGATIVE {x : Fin 2 → ℝ} (hx1 : ∑ k, x k = 1)
    (ω : ℕ → Fin 2) : Zlim witnessG (fun _ _ => 0) x ω = x := by
  have hfun : (fun n => Z witnessG (fun _ _ => 0) n ω x) = fun _ => x :=
    funext fun n => Z_witness_NEGATIVE hx1 n ω
  unfold Zlim
  rw [hfun]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

/-- NEGATIVE. The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The backward limit then depends on the starting shares.
So the independence of the limit from the start fails.
This does not refute existence of a stationary law in this case. -/
theorem stationary_NEGATIVE :
    Zlim witnessG (fun _ _ => 0) witnessX0 (fun _ => 0) ≠
      Zlim witnessG (fun _ _ => 0) witnessY (fun _ => 0) := by
  rw [Zlim_witness_NEGATIVE (by norm_num [witnessX0, Fin.sum_univ_two]),
    Zlim_witness_NEGATIVE (by norm_num [witnessY, Fin.sum_univ_two])]
  intro h
  have h0 := congrFun h 0
  norm_num [witnessX0, witnessY] at h0

end StationaryLaw

end

#print axioms StationaryLaw.shift_preserves
#print axioms StationaryLaw.head_indep_shift
#print axioms StationaryLaw.stationary
#print axioms StationaryLaw.stationary_witness
#print axioms StationaryLaw.stationary_NEGATIVE
