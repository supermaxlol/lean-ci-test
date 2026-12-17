/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernanceMenuDerived1795

/-!
# Viability kernel and transversality (Stage 1796)

Status: PARTIAL. Deterministic viability set
`K > 0, x > 0, ∑ x = 1` is invariant under dated successor.
Kernel is set of states whose whole forward orbit stays
viable; it is invariant and maximal among invariant subsets.
Primitive endowment lies in kernel, no kernel-selected start.
Capital growth factor is
`aggPatience_t * ((1 - delta) + alpha * A)`. Under uniform
factor bound `q < 1`, capital decays geometrically, is bounded
and satisfies terminal condition `K_t → 0`. Exact boundary:
factor above one gives unbounded capital, so boundedness/TVC
is conditional, not automatic. Not claimed: institutional
coordinates kernel, Euler TVC identification, stochastic kernel.
-/

namespace ViabilityKernelTVC1796

open DatedJointExistence Filter Topology

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Viable `(K,x)` states. -/
def ViableSet : Set (ℝ × (I → ℝ)) :=
  {u | 0 < u.1 ∧ (∀ i, 0 < u.2 i) ∧ (∑ i, u.2 i) = 1}

/-- Viability kernel: forward orbit viable at every date. -/
def Kernel (par : Primitives I κ J) : Set (ℝ × (I → ℝ)) :=
  {u | ∀ t, (stepPair par)^[t] u ∈ ViableSet}

omit [Fintype κ] [Fintype J] [Nonempty I] in
theorem kernel_subset_viable (par : Primitives I κ J) :
    Kernel par ⊆ ViableSet := by
  intro u hu
  simpa [Kernel] using hu 0

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Kernel invariance under successor. -/
theorem kernel_invariant (par : Primitives I κ J)
    {u : ℝ × (I → ℝ)} (hu : u ∈ Kernel par) :
    stepPair par u ∈ Kernel par := by
  intro t
  have h := hu (t + 1)
  rwa [Function.iterate_succ_apply] at h

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Kernel maximality: every invariant viable subset is
contained in kernel. -/
theorem kernel_maximal (par : Primitives I κ J)
    {S : Set (ℝ × (I → ℝ))} (hS : S ⊆ ViableSet)
    (hinv : ∀ u ∈ S, stepPair par u ∈ S) :
    S ⊆ Kernel par := by
  intro u hu t
  induction t with
  | zero => simpa using hS hu
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    apply hS
    apply hinv
    -- orbit point at t is in S by strengthening induction
    clear ih
    induction t with
    | zero => simpa using hu
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact hinv _ iht

omit [Fintype κ] [Fintype J] in
/-- Primitive endowment is in kernel: constructed orbit is
viable every date (Stage 1771 pair path composed). -/
theorem endowment_mem_kernel (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    (par.K0, par.x0) ∈ Kernel par := by
  intro t
  have horbit : (stepPair par)^[t] (par.K0, par.x0)
      = pairPath par t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  rw [horbit]
  exact pairPath_spec par hbeta hA hα hδ hK0 hx0 hx0sum t

omit [Nonempty I] in
/-- Capital growth factor on any dated equilibrium path. -/
theorem capital_growth (par : Primitives I κ J) (hA : 0 < par.A)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    (t : ℕ) :
    (z (t + 1)).K = aggPatience par (z t).x
      * ((1 - par.δ) + par.α * par.A) * (z t).K := by
  have hlegs := hz.1 t
  rw [hz.2.1 t, hlegs.2.2.2.2.2.1,
    sOf_mul_output par hA hlegs.1]
  ring

omit [Nonempty I] in
/-- **TVC/boundedness conditional.** Uniform growth factor
below one gives geometric decay and `K_t → 0`. -/
theorem capital_tvc_of_factor_lt_one
    (par : Primitives I κ J) (hA : 0 < par.A) (hδ : par.δ ≤ 1)
    (hα : 0 < par.α)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    {b q : ℝ} (hb : ∀ t, aggPatience par (z t).x ≤ b)
    (hqdef : q = b * ((1 - par.δ) + par.α * par.A))
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ t, (z t).K ≤ q ^ t * (z 0).K) ∧
    Tendsto (fun t => (z t).K) atTop (𝓝 0) := by
  have hfactor_nonneg : 0 ≤ (1 - par.δ) + par.α * par.A := by
    have h1 : 0 ≤ 1 - par.δ := by linarith
    have h2 : 0 ≤ par.α * par.A := mul_nonneg hα.le hA.le
    linarith
  have hstep : ∀ t, (z (t + 1)).K ≤ q * (z t).K := by
    intro t
    rw [capital_growth par hA hz t, hqdef]
    have hK : 0 < (z t).K := (hz.1 t).1
    have hcoef : aggPatience par (z t).x
        * ((1 - par.δ) + par.α * par.A)
        ≤ b * ((1 - par.δ) + par.α * par.A) :=
      mul_le_mul_of_nonneg_right (hb t) hfactor_nonneg
    calc aggPatience par (z t).x
          * ((1 - par.δ) + par.α * par.A) * (z t).K
        ≤ (b * ((1 - par.δ) + par.α * par.A)) * (z t).K :=
          mul_le_mul_of_nonneg_right hcoef hK.le
      _ = b * ((1 - par.δ) + par.α * par.A) * (z t).K := by ring
  have hbound : ∀ t, (z t).K ≤ q ^ t * (z 0).K := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc (z (t + 1)).K ≤ q * (z t).K := hstep t
        _ ≤ q * (q ^ t * (z 0).K) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * (z 0).K := by ring
  refine ⟨hbound, ?_⟩
  have hpow : Tendsto (fun t : ℕ => q ^ t * (z 0).K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (z 0).K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hpow (fun t => (hz.1 t).1.le) hbound

/-- **Headline PARTIAL.** Same path viable, endowment in
kernel, kernel invariant/maximal. -/
theorem viability_kernel_same_path_PARTIAL
    (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (par.K0, par.x0) ∈ Kernel par ∧
      (∀ t, 0 < (z t).K ∧ (∑ i, (z t).x i) = 1) ∧
      (∀ u ∈ Kernel par, stepPair par u ∈ Kernel par) := by
  obtain ⟨z, hz, -, h⟩ :=
    ViabilitySamePath.viability_same_path_PARTIAL par hbeta hA hα
      hα1 hδ hK0 hx0 hx0sum hLbar
  exact ⟨z, hz,
    endowment_mem_kernel par hbeta hA hα hδ hK0 hx0 hx0sum, h,
    fun u hu => kernel_invariant par hu⟩

/-- **Witness.** Witness path capital tends to zero:
growth factor `3/4`. Headline/TVC applied. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      Tendsto (fun t => (z t).K) atTop (𝓝 0) := by
  obtain ⟨z, hz, -⟩ := dated_path_corrected_leg_PARTIAL
    witnessPar (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar]) (by simp [witnessPar])
  refine ⟨z, hz, ?_⟩
  have hb : ∀ t, aggPatience witnessPar (z t).x ≤ 1 / 2 := by
    intro t
    have hx : (z t).x 0 = 1 := by
      simpa using (hz.1 t).2.2.1
    unfold aggPatience witnessPar
    simp [hx]
  exact (capital_tvc_of_factor_lt_one (b := 1 / 2) (q := 3 / 4) witnessPar
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) hz hb (by norm_num [witnessPar])
    (by norm_num) (by norm_num)).2

/-- **NEGATIVE.** Dropping factor below one: growth factor
`3/2` path is unbounded, no transversal bound. Same dated
model with `A = 4, delta = 0`. -/
theorem unbounded_factor_NEGATIVE :
    ∃ par : Primitives (Fin 1) (Fin 1) (Fin 1),
      ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium par z ∧
        ¬ ∃ B : ℝ, ∀ t, (z t).K ≤ B := by
  let par : Primitives (Fin 1) (Fin 1) (Fin 1) :=
    { witnessPar with A := 4, δ := 0 }
  obtain ⟨z, hz, -⟩ := dated_path_corrected_leg_PARTIAL par
    (fun _ => by norm_num [par, witnessPar])
    (by norm_num [par, witnessPar]) (by norm_num [par, witnessPar])
    (by norm_num [par, witnessPar]) (by norm_num [par, witnessPar])
    (fun _ => by norm_num [par, witnessPar])
    (by simp [par, witnessPar])
  refine ⟨par, z, hz, ?_⟩
  have hK : ∀ t, (z t).K = (3 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => rw [hz.2.2.2.1]; norm_num [par, witnessPar]
    | succ t ih =>
      rw [capital_growth par (by norm_num [par, witnessPar]) hz t, ih]
      have hagg : aggPatience par (z t).x = 1 / 2 := by
        have hx : (z t).x 0 = 1 := by
          simpa using (hz.1 t).2.2.1
        unfold aggPatience par witnessPar
        simp [hx]
      rw [hagg]
      norm_num [par, witnessPar]
      ring
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 3 / 2)
  have hBt := hB t
  rw [hK t] at hBt
  exact absurd hBt (not_le.mpr ht)

end ViabilityKernelTVC1796

#print axioms ViabilityKernelTVC1796.kernel_invariant
#print axioms ViabilityKernelTVC1796.kernel_maximal
#print axioms ViabilityKernelTVC1796.endowment_mem_kernel
#print axioms ViabilityKernelTVC1796.capital_growth
#print axioms ViabilityKernelTVC1796.capital_tvc_of_factor_lt_one
#print axioms
  ViabilityKernelTVC1796.viability_kernel_same_path_PARTIAL
#print axioms ViabilityKernelTVC1796.witness_concrete
#print axioms ViabilityKernelTVC1796.unbounded_factor_NEGATIVE
