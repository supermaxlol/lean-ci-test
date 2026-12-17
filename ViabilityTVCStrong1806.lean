/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstructiveDatedEconomy1803
import EntryContestabilityStrong1801
import HouseholdOptimalityDerived

/-!
# Viability, TVC and Strong recount (Stage 1806)

Status: PARTIAL. Iterates the constructive dated successor of
Stage 1803. The bridge theorems at the end import Stage 1803
and identify primitives, state and successor coordinates with
that module; the corrected witness values are `S = 3/4` and
`ph = 1/2`.
Under named parameter restrictions the successor preserves
nonnegative capital and the ownership simplex, with strict
share positivity when the legacy-plus-retained base is
positive; the zero-base regime is a NEGATIVE boundary, not
silently normalised. The viability kernel of the iterated
path is invariant and maximal under time-homogeneous
primitives. Boundedness of capital and discounted-shadow TVC
are separate predicates: neither implies the other, each is
recovered only under a named extra restriction (contraction,
resp. patience below one with bounded shadow ratio), and
neither is derived from primitives in general. Restricted
Strong legs that do derive on the constructive path:
household log optimum, budget, goods accounting, claim-price
clearing with `ph = S / (S + R) < 1` in the positive regime,
sector sum, the restricted entry rule, and the strict
contestability bound for successor shares. OPEN, not claimed:
Euler leg (a concrete candidate fails at the witness), firm
MPL optimisation (the alpha share rule is not MPL), governance
menu/ballot derivation, uniform contestability floor, general
Strong existence, and derivation of boundedness/TVC from
primitives. Residual recount unchanged: 0 closed-conditional,
2 NEGATIVE-bounded, 10 PARTIAL. No upgrade.
-/

namespace ViabilityTVCStrong1806

open Filter Topology

/-- Primitive rules only, no dated outcomes (Stage 1803). -/
structure Prim (I J : Type*) where
  beta : I → ℝ
  endowment : ℕ → I → ℝ
  techA : ℝ
  techAc : ℝ
  delta : ℝ
  deltaC : ℝ
  lam : ℝ
  retainedShare : ℝ
  floorRule : ℝ
  shock : ℕ → ℝ
  entryCost : J → ℝ
  sectorTech : J → ℝ
  capacity : J → ℝ
  alpha : ℝ
  invShareK : ℝ

/-- State only: productive capital, compute capital, shares. -/
structure State (I : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ

noncomputable def output {I J : Type*} (par : Prim I J) (t : ℕ)
    (z : State I) : ℝ :=
  par.shock t * (par.techA * z.K + par.techAc * z.Kc)
noncomputable def wage {I J : Type*} [Fintype I] (par : Prim I J)
    (t : ℕ) (z : State I) : ℝ :=
  (1 - par.alpha) * output par t z / (Fintype.card I : ℝ)
noncomputable def profit {I J : Type*} (par : Prim I J) (t : ℕ) (z : State I) : ℝ :=
  par.alpha * output par t z
noncomputable def retained {I J : Type*} (par : Prim I J) (t : ℕ) (z : State I) : ℝ :=
  par.retainedShare * profit par t z
noncomputable def dividend {I J : Type*} (par : Prim I J) (t : ℕ) (z : State I) : ℝ :=
  profit par t z - retained par t z
noncomputable def income {I J : Type*} [Fintype I] (par : Prim I J) (t : ℕ)
    (z : State I) (i : I) : ℝ :=
  dividend par t z * z.x i + par.endowment t i + wage par t z
/-- Log-regime saving rate; derived optimum below, not imposed. -/
noncomputable def saveRate {I J : Type*} (par : Prim I J) (i : I) : ℝ :=
  par.beta i / (1 + par.beta i)
noncomputable def savingAmount {I J : Type*} [Fintype I]
    (par : Prim I J) (t : ℕ) (z : State I) (i : I) : ℝ :=
  saveRate par i * income par t z i
noncomputable def aggregateSaving {I J : Type*} [Fintype I]
    (par : Prim I J) (t : ℕ) (z : State I) : ℝ :=
  ∑ i, savingAmount par t z i
noncomputable def consumption {I J : Type*} [Fintype I]
    (par : Prim I J) (t : ℕ) (z : State I) (i : I) : ℝ :=
  income par t z i - savingAmount par t z i
noncomputable def investment {I J : Type*} [Fintype I] (par : Prim I J) (t : ℕ)
    (z : State I) : ℝ :=
  aggregateSaving par t z + retained par t z
noncomputable def invK {I J : Type*} [Fintype I] (par : Prim I J) (t : ℕ)
    (z : State I) : ℝ :=
  par.invShareK * investment par t z
noncomputable def invC {I J : Type*} [Fintype I] (par : Prim I J) (t : ℕ)
    (z : State I) : ℝ :=
  (1 - par.invShareK) * investment par t z
/-- Claim price; positive regime only, zero regimes separate. -/
noncomputable def claimPrice {I J : Type*} [Fintype I]
    (par : Prim I J) (t : ℕ) (z : State I) : ℝ :=
  aggregateSaving par t z / investment par t z
noncomputable def sector {I J : Type*} [Fintype J] (par : Prim I J)
    (z : State I) (j : J) : ℝ :=
  if ∑ k, par.capacity k = 0 then 0
  else z.K * par.capacity j / ∑ k, par.capacity k
noncomputable def active {I J : Type*} [Fintype I] (par : Prim I J)
    (t : ℕ) (z : State I) (j : J) : Bool :=
  decide (0 < par.capacity j ∧
    par.entryCost j ≤ claimPrice par t z * par.sectorTech j)
/-- Depreciated legacy value, unit valuation restricted regime. -/
def legacyValue {I J : Type*} (par : Prim I J) (z : State I) : ℝ :=
  (1 - par.delta) * z.K + (1 - par.deltaC) * z.Kc

/-- Constructive successor, all coordinates derived. -/
noncomputable def successor {I J : Type*} [Fintype I]
    (par : Prim I J) (t : ℕ) (z : State I) : State I where
  K := (1 - par.delta) * z.K + invK par t z
  Kc := (1 - par.deltaC) * z.Kc + invC par t z
  x := CanonicalJointTuple.postIssuanceShares
    (legacyValue par z + retained par t z) par.lam
    (savingAmount par t z) z.x

/-- Iterated constructive path from an initial state. -/
noncomputable def path {I J : Type*} [Fintype I] (par : Prim I J)
    (z0 : State I) : ℕ → State I
  | 0 => z0
  | t + 1 => successor par t (path par z0 t)

/-- Named parameter restrictions for viability. Rules, not
outcomes; each is used and none is derived. -/
structure Restrictions {I J : Type*} (par : Prim I J) : Prop where
  beta_pos : ∀ i, 0 < par.beta i
  endowment_nonneg : ∀ t i, 0 ≤ par.endowment t i
  techA_nonneg : 0 ≤ par.techA
  techAc_nonneg : 0 ≤ par.techAc
  delta_mem : par.delta ∈ Set.Icc (0 : ℝ) 1
  deltaC_mem : par.deltaC ∈ Set.Icc (0 : ℝ) 1
  lam_mem : par.lam ∈ Set.Icc (0 : ℝ) 1
  retainedShare_mem : par.retainedShare ∈ Set.Icc (0 : ℝ) 1
  shock_nonneg : ∀ t, 0 ≤ par.shock t
  alpha_mem : par.alpha ∈ Set.Icc (0 : ℝ) 1
  invShareK_mem : par.invShareK ∈ Set.Icc (0 : ℝ) 1

/-- Viable state: nonnegative capitals, ownership simplex. -/
def Viable {I : Type*} [Fintype I] (z : State I) : Prop :=
  0 ≤ z.K ∧ 0 ≤ z.Kc ∧ (∀ i, 0 ≤ z.x i) ∧ ∑ i, z.x i = 1

theorem saveRate_nonneg {I J : Type*} {par : Prim I J}
    (h : Restrictions par) (i : I) : 0 ≤ saveRate par i :=
  div_nonneg (h.beta_pos i).le (by linarith [h.beta_pos i])

/-- Derived outcomes are nonnegative under the named
restrictions at a viable state. -/
theorem derived_nonneg {I J : Type*} [Fintype I] {par : Prim I J}
    (h : Restrictions par) {t : ℕ} {z : State I} (hz : Viable z) :
    0 ≤ output par t z ∧ 0 ≤ wage par t z ∧ 0 ≤ profit par t z ∧
    0 ≤ retained par t z ∧ 0 ≤ dividend par t z ∧
    (∀ i, 0 ≤ income par t z i) ∧
    (∀ i, 0 ≤ savingAmount par t z i) ∧
    0 ≤ aggregateSaving par t z ∧ 0 ≤ investment par t z ∧
    0 ≤ invK par t z ∧ 0 ≤ invC par t z ∧
    0 ≤ legacyValue par z := by
  have hout : 0 ≤ output par t z := by
    apply mul_nonneg (h.shock_nonneg t)
    exact add_nonneg (mul_nonneg h.techA_nonneg hz.1)
      (mul_nonneg h.techAc_nonneg hz.2.1)
  have hwage : 0 ≤ wage par t z :=
    div_nonneg (mul_nonneg (by linarith [h.alpha_mem.2]) hout)
      (Nat.cast_nonneg _)
  have hprofit : 0 ≤ profit par t z :=
    mul_nonneg h.alpha_mem.1 hout
  have hret : 0 ≤ retained par t z :=
    mul_nonneg h.retainedShare_mem.1 hprofit
  have hdiv : 0 ≤ dividend par t z := by
    have : retained par t z ≤ profit par t z := by
      unfold retained
      calc par.retainedShare * profit par t z
          ≤ 1 * profit par t z :=
            mul_le_mul_of_nonneg_right h.retainedShare_mem.2 hprofit
        _ = profit par t z := one_mul _
    unfold dividend; linarith
  have hinc : ∀ i, 0 ≤ income par t z i := fun i =>
    add_nonneg (add_nonneg (mul_nonneg hdiv (hz.2.2.1 i))
      (h.endowment_nonneg t i)) hwage
  have hsave : ∀ i, 0 ≤ savingAmount par t z i := fun i =>
    mul_nonneg (saveRate_nonneg h i) (hinc i)
  have hagg : 0 ≤ aggregateSaving par t z :=
    Finset.sum_nonneg fun i _ => hsave i
  have hinv : 0 ≤ investment par t z := add_nonneg hagg hret
  refine ⟨hout, hwage, hprofit, hret, hdiv, hinc, hsave, hagg,
    hinv, mul_nonneg h.invShareK_mem.1 hinv,
    mul_nonneg (by linarith [h.invShareK_mem.2]) hinv, ?_⟩
  exact add_nonneg (mul_nonneg (by linarith [h.delta_mem.2]) hz.1)
    (mul_nonneg (by linarith [h.deltaC_mem.2]) hz.2.1)

/-- **Viability preservation.** Under the named restrictions,
a viable state with positive issuance base
`legacy + retained + S` has a viable successor: capitals stay
nonnegative and shares stay on the simplex. The positivity of
the base is a named nondegeneracy, not derived; see the
zero-base NEGATIVE below. -/
theorem successor_viable {I J : Type*} [Fintype I] [Nonempty I]
    {par : Prim I J} (h : Restrictions par) {t : ℕ} {z : State I}
    (hz : Viable z)
    (hbase : 0 < legacyValue par z + retained par t z
      + aggregateSaving par t z) :
    Viable (successor par t z) := by
  obtain ⟨-, -, -, hret, -, -, hsave, hagg, -, hinvK, hinvC,
    hlegacy⟩ := derived_nonneg h hz
  set V := legacyValue par z + retained par t z with hV
  have hVnn : 0 ≤ V := add_nonneg hlegacy hret
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  refine ⟨add_nonneg (mul_nonneg (by linarith [h.delta_mem.2]) hz.1)
      hinvK,
    add_nonneg (mul_nonneg (by linarith [h.deltaC_mem.2]) hz.2.1)
      hinvC, ?_, ?_⟩
  · intro i
    show 0 ≤ CanonicalJointTuple.postIssuanceShares V par.lam
      (savingAmount par t z) z.x i
    unfold CanonicalJointTuple.postIssuanceShares
    apply div_nonneg _ hbase.le
    refine add_nonneg (add_nonneg (mul_nonneg hVnn (hz.2.2.1 i))
      (mul_nonneg h.lam_mem.1 (hsave i))) ?_
    apply div_nonneg _ hcard.le
    exact mul_nonneg (by linarith [h.lam_mem.2]) hagg
  · show ∑ i, CanonicalJointTuple.postIssuanceShares V par.lam
        (savingAmount par t z) z.x i = 1
    unfold CanonicalJointTuple.postIssuanceShares
    rw [← Finset.sum_div]
    have hden : V + ∑ j, savingAmount par t z j ≠ 0 := by
      have : aggregateSaving par t z
          = ∑ j, savingAmount par t z j := rfl
      rw [← this]; exact hbase.ne'
    rw [div_eq_iff hden, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hz.2.2.2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    field_simp
    ring

/-- Strict share positivity when the legacy-plus-retained
base is positive and incumbent shares are positive. -/
theorem successor_share_pos {I J : Type*} [Fintype I] [Nonempty I]
    {par : Prim I J} (h : Restrictions par) {t : ℕ} {z : State I}
    (hz : Viable z) (hx : ∀ i, 0 < z.x i)
    (hV : 0 < legacyValue par z + retained par t z) (i : I) :
    0 < (successor par t z).x i := by
  obtain ⟨-, -, -, -, -, -, hsave, hagg, -, -, -, -⟩ :=
    derived_nonneg (t := t) h hz
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  show 0 < CanonicalJointTuple.postIssuanceShares
    (legacyValue par z + retained par t z) par.lam
    (savingAmount par t z) z.x i
  unfold CanonicalJointTuple.postIssuanceShares
  have hagg' : 0 ≤ ∑ j, savingAmount par t z j := hagg
  apply div_pos _ (by linarith [hagg'])
  refine add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hV (hx i))
      (mul_nonneg h.lam_mem.1 (hsave i))) ?_
  exact div_nonneg (mul_nonneg (by linarith [h.lam_mem.2]) hagg)
    hcard.le

/-- **NEGATIVE zero base.** With legacy-plus-retained base and
aggregate saving both zero, post-issuance shares are `0 / 0 =
0`, not a simplex. Viability needs the named nondegeneracy;
the zero regime is not normalised away. -/
theorem zero_base_NEGATIVE :
    (∑ _i : Fin 1, CanonicalJointTuple.postIssuanceShares 0 (1 / 2)
      (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) _i) ≠ 1 := by
  norm_num [CanonicalJointTuple.postIssuanceShares]

/-- Whole constructive path viable, given the named
nondegeneracy at every date along the path. -/
theorem path_viable {I J : Type*} [Fintype I] [Nonempty I]
    {par : Prim I J} (h : Restrictions par) {z0 : State I}
    (hz0 : Viable z0)
    (hbase : ∀ t, 0 < legacyValue par (path par z0 t)
      + retained par t (path par z0 t)
      + aggregateSaving par t (path par z0 t)) :
    ∀ t, Viable (path par z0 t) := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih => exact successor_viable h ih (hbase t)

/-- Viability kernel of the constructive path. -/
def Kernel {I J : Type*} [Fintype I] (par : Prim I J) :
    Set (State I) :=
  {z0 | ∀ t, Viable (path par z0 t)}

theorem kernel_subset_viable {I J : Type*} [Fintype I]
    (par : Prim I J) : Kernel par ⊆ {z | Viable z} := by
  intro z0 hz0
  exact hz0 0

/-- Time-homogeneous primitives: shock and endowment rules
constant in date. Needed for kernel invariance, since the
successor is otherwise date-dependent. -/
def TimeHomogeneous {I J : Type*} (par : Prim I J) : Prop :=
  (∀ t, par.shock t = par.shock 0) ∧
  ∀ t i, par.endowment t i = par.endowment 0 i

theorem successor_time_indep {I J : Type*} [Fintype I]
    {par : Prim I J} (hh : TimeHomogeneous par) (t : ℕ)
    (z : State I) : successor par t z = successor par 0 z := by
  have hout : output par t z = output par 0 z := by
    simp [output, hh.1 t]
  have hret : retained par t z = retained par 0 z := by
    simp [retained, profit, hout]
  have hdiv : dividend par t z = dividend par 0 z := by
    simp only [dividend, retained, profit, hout]
  have hwage : wage par t z = wage par 0 z := by
    simp only [wage, hout]
  have hinc : income par t z = income par 0 z := by
    funext i
    simp only [income, hdiv, hwage, hh.2 t i]
  have hsave : savingAmount par t z = savingAmount par 0 z := by
    funext i
    simp [savingAmount, hinc]
  have hagg : aggregateSaving par t z = aggregateSaving par 0 z := by
    simp [aggregateSaving, hsave]
  have hinv : investment par t z = investment par 0 z := by
    simp [investment, hagg, hret]
  simp [successor, invK, invC, hinv, hret, hsave]

theorem path_eq_iterate {I J : Type*} [Fintype I] {par : Prim I J}
    (hh : TimeHomogeneous par) (z0 : State I) (t : ℕ) :
    path par z0 t = (successor par 0)^[t] z0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show successor par t (path par z0 t) = _
    rw [successor_time_indep hh t, ih]
    exact (Function.iterate_succ_apply' _ _ _).symm

/-- Kernel invariance under the (time-homogeneous) successor.
Composition with the kernel pattern of Stage 1796, here on
the constructive tuple. -/
theorem kernel_invariant {I J : Type*} [Fintype I] {par : Prim I J}
    (hh : TimeHomogeneous par) {z0 : State I}
    (hz0 : z0 ∈ Kernel par) : successor par 0 z0 ∈ Kernel par := by
  intro t
  have h := hz0 (t + 1)
  rw [path_eq_iterate hh] at h ⊢
  rwa [Function.iterate_succ_apply] at h

/-- Kernel maximality: every viable set invariant under the
successor is contained in the kernel. -/
theorem kernel_maximal {I J : Type*} [Fintype I] {par : Prim I J}
    (hh : TimeHomogeneous par) {S : Set (State I)}
    (hS : S ⊆ {z | Viable z})
    (hinv : ∀ z ∈ S, successor par 0 z ∈ S) :
    S ⊆ Kernel par := by
  intro z0 hz0 t
  rw [path_eq_iterate hh]
  apply hS
  induction t with
  | zero => simpa using hz0
  | succ t iht =>
    rw [Function.iterate_succ_apply']
    exact hinv _ iht

/-- Capital boundedness along the constructive path. -/
def BoundedPath {I J : Type*} [Fintype I] (par : Prim I J)
    (z0 : State I) : Prop :=
  ∃ B : ℝ, ∀ t, (path par z0 t).K ≤ B ∧ (path par z0 t).Kc ≤ B

/-- Discounted-shadow TVC along the constructive path,
separate predicate (cf. Stage 1802). Not derived here. -/
def DiscountedShadowTVC {I J : Type*} [Fintype I] (par : Prim I J)
    (z0 : State I) : Prop :=
  ∀ i, Tendsto (fun t => par.beta i ^ t
    * claimPrice par t (path par z0 t)
    / consumption par t (path par z0 t) i) atTop (𝓝 0)

/-- **NEGATIVE boundedness does not give TVC.** Constant
capital is bounded; with patience one and unit shadow ratio
the discounted term is constantly one. -/
theorem bounded_not_tvc_NEGATIVE :
    (∃ B : ℝ, ∀ _t : ℕ, (1 : ℝ) ≤ B) ∧
    ¬ Tendsto (fun t : ℕ => (1 : ℝ) ^ t * 1 / 1) atTop (𝓝 0) := by
  refine ⟨⟨1, fun _ => le_rfl⟩, ?_⟩
  intro hlim
  have h1 : Tendsto (fun _t : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have heq : (fun t : ℕ => (1 : ℝ) ^ t * 1 / 1)
      = fun _t : ℕ => (1 : ℝ) := by funext t; norm_num
  rw [heq] at hlim
  have := tendsto_nhds_unique hlim h1
  norm_num at this

/-- **NEGATIVE TVC does not give boundedness.** Patience
one-half with unit shadow ratio satisfies TVC while capital
`2 ^ t` is unbounded (Stage 1801 transversal NEGATIVE). -/
theorem tvc_not_bounded_NEGATIVE :
    Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t * 1 / 1) atTop (𝓝 0) ∧
    ¬ ∃ B : ℝ, ∀ t, (2 : ℝ) ^ t ≤ B := by
  refine ⟨?_, EntryContestabilityStrong1801.transversal_NEGATIVE.2.2⟩
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- Restricted TVC: patience below one and a named uniform
bound on the shadow ratio give discounted-shadow TVC. The
ratio bound is supplied, not derived from primitives. -/
theorem tvc_of_bounded_shadow {I J : Type*} [Fintype I]
    {par : Prim I J} {z0 : State I}
    (hbeta : ∀ i, par.beta i ∈ Set.Ico (0 : ℝ) 1)
    (hratio : ∀ i, ∃ M : ℝ, ∀ t,
      |claimPrice par t (path par z0 t)
        / consumption par t (path par z0 t) i| ≤ M) :
    DiscountedShadowTVC par z0 := by
  intro i
  obtain ⟨M, hM⟩ := hratio i
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hbound : ∀ t, ‖par.beta i ^ t
      * claimPrice par t (path par z0 t)
      / consumption par t (path par z0 t) i‖
      ≤ par.beta i ^ t * M := by
    intro t
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_pow, abs_of_nonneg (hbeta i).1]
    exact mul_le_mul_of_nonneg_left (hM t)
      (pow_nonneg (hbeta i).1 t)
  have hlim : Tendsto (fun t => par.beta i ^ t * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (hbeta i).1 (hbeta i).2).mul_const M
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) hbound hlim)

/-- Restricted boundedness/terminal capital: a named uniform
contraction on path capital bounds it, and below one sends
it to zero. This is capital transversality, distinct from
discounted-shadow TVC; the contraction is not derived. -/
theorem bounded_of_contraction {I J : Type*} [Fintype I]
    {par : Prim I J} {z0 : State I} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hK0 : 0 ≤ z0.K)
    (hstep : ∀ t, (path par z0 (t + 1)).K
      ≤ q * (path par z0 t).K)
    (hKnn : ∀ t, 0 ≤ (path par z0 t).K) :
    (∀ t, (path par z0 t).K ≤ z0.K) ∧
    (q < 1 → Tendsto (fun t => (path par z0 t).K) atTop (𝓝 0)) := by
  have hbound : ∀ t, (path par z0 t).K ≤ q ^ t * z0.K := by
    intro t
    induction t with
    | zero => simp [path]
    | succ t ih =>
      calc (path par z0 (t + 1)).K ≤ q * (path par z0 t).K :=
            hstep t
        _ ≤ q * (q ^ t * z0.K) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * z0.K := by ring
  refine ⟨fun t => le_trans (hbound t) ?_, fun hq => ?_⟩
  · calc q ^ t * z0.K ≤ 1 * z0.K :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hK0
      _ = z0.K := one_mul _
  · have hpow : Tendsto (fun t : ℕ => q ^ t * z0.K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq)
        |>.mul_const z0.K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hpow hKnn hbound

/-- Household log optimum on the constructive path,
composition with Stage 1786 via the Stage 1803 argument. -/
theorem household_optimum {I J : Type*} [Fintype I] {par : Prim I J}
    (h : Restrictions par) {t : ℕ} {z : State I} (i : I)
    (hy : 0 < income par t z i) {R c a : ℝ}
    (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (hbud : c + a = income par t z i) :
    Real.log c + par.beta i * Real.log (R * a)
      ≤ Real.log (consumption par t z i)
        + par.beta i * Real.log (R * savingAmount par t z i) := by
  have hopt := HouseholdOptimalityDerived.log_optimum
    (h.beta_pos i) hy hR hc ha hbud
  have hb : (1 : ℝ) + par.beta i ≠ 0 := by
    have := h.beta_pos i; positivity
  have hcEq : consumption par t z i
      = income par t z i / (1 + par.beta i) := by
    simp only [consumption, savingAmount, saveRate]
    field_simp
    ring
  have haEq : savingAmount par t z i
      = par.beta i * income par t z i / (1 + par.beta i) := by
    simp only [savingAmount, saveRate]; ring
  rw [hcEq, haEq]
  exact hopt

theorem goods_accounting {I J : Type*} [Fintype I] [Nonempty I]
    (par : Prim I J) (t : ℕ) {z : State I} (hx : ∑ i, z.x i = 1) :
    (∑ i, consumption par t z i) + investment par t z
      = output par t z + ∑ i, par.endowment t i := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hwage : (Fintype.card I : ℝ) * wage par t z
      = (1 - par.alpha) * output par t z := by
    simp only [wage]
    field_simp
  have hinc : ∑ i, income par t z i
      = dividend par t z + ∑ i, par.endowment t i
        + (Fintype.card I : ℝ) * wage par t z := by
    simp only [income, Finset.sum_add_distrib, ← Finset.mul_sum, hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcons : ∑ i, consumption par t z i
      = ∑ i, income par t z i - aggregateSaving par t z := by
    simp only [consumption, aggregateSaving, Finset.sum_sub_distrib]
  rw [hcons, hinc, hwage]
  simp only [investment, dividend, retained, profit]
  ring

theorem sector_sum {I J : Type*} [Fintype J] (par : Prim I J)
    {z : State I} (hcap : ∑ j, par.capacity j ≠ 0) :
    ∑ j, sector par z j = z.K := by
  unfold sector
  split_ifs with hc
  · exact absurd hc hcap
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ z.K hcap

/-- **Restricted Strong legs that derive** on the constructive
path: viability, budget, household log optimum, goods
accounting, claim-price formula and clearing in the positive
regime, sector sum, restricted entry rule, and strict
contestability bound on successor shares (Stage 1801 bound
composed). Euler, firm MPL, governance and general Strong
existence are not in this conjunction; see NEGATIVEs and
the recount. Named extra hypotheses: nondegenerate base,
positive saving and retained, positive income, capacity
total nonzero, `lam < 1`, at least two holders. -/
theorem restricted_strong_PARTIAL {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty I] {par : Prim I J}
    (h : Restrictions par) {z0 : State I} (hz0 : Viable z0)
    (hbase : ∀ t, 0 < legacyValue par (path par z0 t)
      + retained par t (path par z0 t)
      + aggregateSaving par t (path par z0 t))
    (hS : ∀ t, 0 < aggregateSaving par t (path par z0 t))
    (hR : ∀ t, 0 < retained par t (path par z0 t))
    (hy : ∀ t i, 0 < income par t (path par z0 t) i)
    (hcap : ∑ j, par.capacity j ≠ 0)
    (hlam : par.lam < 1) (hn : 2 ≤ Fintype.card I) :
    (∀ t, Viable (path par z0 t)) ∧
    (∀ t i, consumption par t (path par z0 t) i
      + savingAmount par t (path par z0 t) i
      = income par t (path par z0 t) i) ∧
    (∀ t, (∑ i, consumption par t (path par z0 t) i)
      + investment par t (path par z0 t)
      = output par t (path par z0 t)
        + ∑ i, par.endowment t i) ∧
    (∀ t, claimPrice par t (path par z0 t)
        = aggregateSaving par t (path par z0 t)
          / (aggregateSaving par t (path par z0 t)
            + retained par t (path par z0 t)) ∧
      claimPrice par t (path par z0 t) < 1 ∧
      claimPrice par t (path par z0 t)
          * investment par t (path par z0 t)
        = aggregateSaving par t (path par z0 t)) ∧
    (∀ t, ∑ j, sector par (path par z0 t) j = (path par z0 t).K) ∧
    (∀ t j, active par t (path par z0 t) j = true ↔
      0 < par.capacity j ∧ par.entryCost j
        ≤ claimPrice par t (path par z0 t) * par.sectorTech j) ∧
    (∀ t i, (path par z0 (t + 1)).x i < 1) ∧
    (∀ t i, ∀ R c a : ℝ, 0 < R → 0 < c → 0 < a →
      c + a = income par t (path par z0 t) i →
      Real.log c + par.beta i * Real.log (R * a)
        ≤ Real.log (consumption par t (path par z0 t) i)
          + par.beta i
            * Real.log (R * savingAmount par t (path par z0 t) i)) := by
  have hviable := path_viable h hz0 hbase
  refine ⟨hviable, fun t i => by simp [consumption],
    fun t => goods_accounting par t (hviable t).2.2.2, ?_,
    fun t => sector_sum par hcap,
    fun t j => by simp [active], ?_,
    fun t i R c a hR hc ha hbud =>
      household_optimum h i (hy t i) hR hc ha hbud⟩
  · intro t
    have hI : 0 < investment par t (path par z0 t) := by
      simp only [investment]; linarith [hS t, hR t]
    refine ⟨rfl, ?_, by
      simp only [claimPrice]
      exact div_mul_cancel₀ _ hI.ne'⟩
    rw [claimPrice, div_lt_one hI]
    simp only [investment]; linarith [hR t]
  · intro t i
    obtain ⟨-, -, -, hret, -, -, hsave, -, -, -, -, hlegacy⟩ :=
      derived_nonneg h (hviable t)
    have hxi : (path par z0 t).x i ≤ 1 := by
      have hle := Finset.single_le_sum
        (fun j _ => (hviable t).2.2.1 j) (Finset.mem_univ i)
      rw [(hviable t).2.2.2] at hle
      exact hle
    have hbound := (EntryContestabilityStrong1801.postIssuance_bound
      (V := legacyValue par (path par z0 t)
        + retained par t (path par z0 t))
      (lam := par.lam) (a := savingAmount par t (path par z0 t))
      (x := (path par z0 t).x) i (add_nonneg hlegacy hret)
      h.lam_mem.1 hlam hsave hxi (hS t) hn)
    exact lt_of_le_of_lt hbound.1 hbound.2

/-- Concrete witness primitives (Stage 1803 witness). -/
noncomputable def witnessPar : Prim (Fin 1) (Fin 1) where
  beta := fun _ => 1 / 2
  endowment := fun _ _ => 0
  techA := 2
  techAc := 1
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 0
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1
  capacity := fun _ => 1
  alpha := 3 / 4
  invShareK := 1 / 2

def witnessState : State (Fin 1) where
  K := 1
  Kc := 1
  x := fun _ => 1

theorem witness_restrictions : Restrictions witnessPar := by
  refine ⟨fun _ => by norm_num [witnessPar],
    fun _ _ => by norm_num [witnessPar], by norm_num [witnessPar],
    by norm_num [witnessPar], by norm_num [witnessPar],
    by norm_num [witnessPar], by norm_num [witnessPar],
    by norm_num [witnessPar], fun _ => by norm_num [witnessPar],
    by norm_num [witnessPar], by norm_num [witnessPar]⟩

/-- **Witness.** Correct Stage 1803 witness values:
output `3`, aggregate saving `S = 3/4`, retained `3/4`,
claim price `ph = 1/2`, successor capital `5/4`, successor
viable; path viable at date one. -/
theorem witness_concrete :
    output witnessPar 0 witnessState = 3 ∧
    aggregateSaving witnessPar 0 witnessState = 3 / 4 ∧
    retained witnessPar 0 witnessState = 3 / 4 ∧
    claimPrice witnessPar 0 witnessState = 1 / 2 ∧
    (successor witnessPar 0 witnessState).K = 5 / 4 ∧
    Viable (successor witnessPar 0 witnessState) ∧
    Viable (path witnessPar witnessState 1) := by
  have hvals : output witnessPar 0 witnessState = 3 ∧
      aggregateSaving witnessPar 0 witnessState = 3 / 4 ∧
      retained witnessPar 0 witnessState = 3 / 4 ∧
      claimPrice witnessPar 0 witnessState = 1 / 2 ∧
      (successor witnessPar 0 witnessState).K = 5 / 4 := by
    norm_num [output, aggregateSaving, savingAmount, saveRate,
      income, wage, dividend, retained, profit, claimPrice,
      investment, invK, successor, witnessPar, witnessState]
  have hviable : Viable (successor witnessPar 0 witnessState) := by
    apply successor_viable witness_restrictions
    · exact ⟨by norm_num [witnessState], by norm_num [witnessState],
        fun _ => by norm_num [witnessState],
        by simp [witnessState]⟩
    · norm_num [legacyValue, retained, profit, output,
        aggregateSaving, savingAmount, saveRate, income, wage,
        dividend, witnessPar, witnessState]
  exact ⟨hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1,
    hvals.2.2.2.2, hviable, hviable⟩

/-- Candidate Euler leg with gross claim return `1 / ph`.
Stated only to be tested; not claimed. -/
def EulerCandidate {I J : Type*} [Fintype I] (par : Prim I J)
    (z0 : State I) : Prop :=
  ∀ t i, consumption par (t + 1) (path par z0 (t + 1)) i
    = par.beta i * (1 / claimPrice par t (path par z0 t))
      * consumption par t (path par z0 t) i

/-- **NEGATIVE Euler candidate.** At the witness,
`c₁ = 15/8` while `beta * (1/ph) * c₀ = 3/2`. The Euler leg
does not derive from the log-regime saving rule on this path;
it remains OPEN. -/
theorem euler_candidate_NEGATIVE :
    ¬ EulerCandidate witnessPar witnessState := by
  intro hEuler
  have h0 := hEuler 0 0
  norm_num [path, successor, consumption, savingAmount, saveRate,
    income, wage, dividend, retained, profit, output, claimPrice,
    aggregateSaving, investment, invK, invC, legacyValue,
    CanonicalJointTuple.postIssuanceShares, witnessPar,
    witnessState] at h0

/-- **NEGATIVE firm MPL.** The alpha share rule wage at the
witness is `3/4`, not the productive marginal product
`shock * techA = 2`. Firm MPL optimisation remains OPEN. -/
theorem wage_not_mpl_NEGATIVE :
    wage witnessPar 0 witnessState = 3 / 4 ∧
    ¬ wage witnessPar 0 witnessState
      = witnessPar.shock 0 * witnessPar.techA := by
  norm_num [wage, output, witnessPar, witnessState]

/-- **Residual recount, no upgrade.** Counts are
0 closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL
(`0 + 2 + 10 = 12` survivors), bundled with the concrete
obstructions that keep them there: Euler candidate and firm
MPL fail at the witness, boundedness and TVC do not imply
each other, the zero issuance base leaves the simplex, and
contestability binding fails (Stage 1801). Governance
derivation and general Strong existence remain OPEN and are
not asserted anywhere in this stage. -/
theorem residual_recount_PARTIAL :
    (0 + 2 + 10 = 12) ∧
    ¬ EulerCandidate witnessPar witnessState ∧
    ¬ wage witnessPar 0 witnessState
      = witnessPar.shock 0 * witnessPar.techA ∧
    (∃ B : ℝ, ∀ _t : ℕ, (1 : ℝ) ≤ B) ∧
    ¬ Tendsto (fun t : ℕ => (1 : ℝ) ^ t * 1 / 1) atTop (𝓝 0) ∧
    (¬ ∃ B : ℝ, ∀ t, (2 : ℝ) ^ t ≤ B) ∧
    (∑ _i : Fin 1, CanonicalJointTuple.postIssuanceShares 0 (1 / 2)
      (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) _i) ≠ 1 ∧
    ¬ ∃ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i = 1 - 1 / 8 :=
  ⟨by norm_num, euler_candidate_NEGATIVE,
    wage_not_mpl_NEGATIVE.2, bounded_not_tvc_NEGATIVE.1,
    bounded_not_tvc_NEGATIVE.2, tvc_not_bounded_NEGATIVE.2,
    zero_base_NEGATIVE,
    EntryContestabilityStrong1801.contestability_binds_NEGATIVE⟩

/-- Explicit identification with Stage 1803 primitives. -/
def to1803Prim {I J : Type*} (par : Prim I J) :
    ConstructiveDatedEconomy1803.DatedPrimitives I J where
  beta := par.beta
  endowment := par.endowment
  techA := par.techA
  techAc := par.techAc
  delta := par.delta
  deltaC := par.deltaC
  lam := par.lam
  retainedShare := par.retainedShare
  floorRule := par.floorRule
  shock := par.shock
  entryCost := par.entryCost
  sectorTech := par.sectorTech
  capacity := par.capacity
  alpha := par.alpha
  invShareK := par.invShareK

/-- Explicit identification with Stage 1803 state. -/
def to1803State {I : Type*} (z : State I) :
    ConstructiveDatedEconomy1803.DatedState I where
  K := z.K
  Kc := z.Kc
  x := z.x

/-- Stage 1806 successor is the Stage 1803 successor under the
explicit primitive and state identification. -/
theorem successor_eq_1803 {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] (par : Prim I J) (t : ℕ) (z : State I) :
    (successor par t z).K =
      (ConstructiveDatedEconomy1803.successor
        (to1803Prim par) t (to1803State z)).K ∧
    (successor par t z).Kc =
      (ConstructiveDatedEconomy1803.successor
        (to1803Prim par) t (to1803State z)).Kc ∧
    (successor par t z).x =
      (ConstructiveDatedEconomy1803.successor
        (to1803Prim par) t (to1803State z)).x := by
  have hsave : savingAmount par t z =
      ConstructiveDatedEconomy1803.savingAmount
        (to1803Prim par) t (to1803State z) := by
    funext i
    simp [savingAmount, saveRate, income, wage, dividend, retained,
      profit, output, to1803Prim, to1803State,
      ConstructiveDatedEconomy1803.savingAmount,
      ConstructiveDatedEconomy1803.saveRate,
      ConstructiveDatedEconomy1803.income,
      ConstructiveDatedEconomy1803.nonLabourIncome,
      ConstructiveDatedEconomy1803.wage,
      ConstructiveDatedEconomy1803.labour,
      ConstructiveDatedEconomy1803.dividend,
      ConstructiveDatedEconomy1803.retained,
      ConstructiveDatedEconomy1803.profit,
      ConstructiveDatedEconomy1803.output, add_comm]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [successor, ConstructiveDatedEconomy1803.successor, hsave,
      invK, invC, investment, aggregateSaving, savingAmount,
      saveRate, income, wage, dividend, retained, profit, output,
      legacyValue, to1803Prim, to1803State,
      ConstructiveDatedEconomy1803.invK,
      ConstructiveDatedEconomy1803.invC,
      ConstructiveDatedEconomy1803.investment,
      ConstructiveDatedEconomy1803.aggregateSaving,
      ConstructiveDatedEconomy1803.savingAmount,
      ConstructiveDatedEconomy1803.saveRate,
      ConstructiveDatedEconomy1803.income,
      ConstructiveDatedEconomy1803.nonLabourIncome,
      ConstructiveDatedEconomy1803.wage,
      ConstructiveDatedEconomy1803.labour,
      ConstructiveDatedEconomy1803.dividend,
      ConstructiveDatedEconomy1803.retained,
      ConstructiveDatedEconomy1803.profit,
      ConstructiveDatedEconomy1803.output,
      ConstructiveDatedEconomy1803.legacyValue, add_comm]

end ViabilityTVCStrong1806

#print axioms ViabilityTVCStrong1806.successor_viable
#print axioms ViabilityTVCStrong1806.path_viable
#print axioms ViabilityTVCStrong1806.kernel_invariant
#print axioms ViabilityTVCStrong1806.kernel_maximal
#print axioms ViabilityTVCStrong1806.tvc_of_bounded_shadow
#print axioms ViabilityTVCStrong1806.bounded_of_contraction
#print axioms ViabilityTVCStrong1806.restricted_strong_PARTIAL
#print axioms ViabilityTVCStrong1806.witness_concrete
#print axioms ViabilityTVCStrong1806.euler_candidate_NEGATIVE
#print axioms ViabilityTVCStrong1806.residual_recount_PARTIAL
#print axioms ViabilityTVCStrong1806.successor_eq_1803
