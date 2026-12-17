/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OnePathCapstone

/-!
# Kappa semantic split and compatibility audit (Stage 1791)

Status: PARTIAL. Priority audit before sector etc.
Old base leg: `kappaS i = c * beta i` with one common `c`,
plus supplied normalisation `sum kappaS = kappaNorm`.
Strong/household leg: `kappaS i = beta i / (1 + beta i)`.
For positive beta, both force `c = 1 / (1 + beta i)` for
every i, hence homogeneous patience. Homogeneous boundary:
`beta i = b`, `c = 1 / (1 + b)`,
`kappaNorm = card I * b / (1 + b)`, derived not supplied.
Decision adopted 2026-12-17: semantic split first, then
corrected heterogeneous saving rate. `beta_i` patience primitive.
`s_i,t` actual saving rate out of income, derived from exact
household problem. `a_i,t = s_i,t * y_i,t` saving amount.
`omega_i,t = a_i,t / sum_j a_j,t` ownership weight.
Canonical `kappaS` was conflated: consumption leg uses saving
rate, issuance leg uses saving amount, successor `saveStep
kappaS x` uses ownership weight assuming income proportional
to shares. Drop common-c proportionality and supplied
normalisation. Candidate `s_i = beta_i/(1+beta_i)` is log
two-period income regime only: maximise
`log c + beta log (R a)` subject `c+a=y`. It is not generic:
log wealth regime saving fraction is `beta` (Stage 1257),
CRRA wealth saving share is `(beta R^(1-sigma))^(1/sigma)`
(Stage 1178), no-borrowing actual saving can be zero at KKT
corner (Stage 1183). Canonical successor restated to explicit stock-flow issuance:
existing ESC stock value retained at shares x, new issuance
value A=sum a_i allocated lam by saving amounts (omega only
when A nonzero) and 1-lam equally. Omega is not entire
post-issuance transition. Zero total saving separate: A=0,
V nonzero gives x'=x, no division by zero. Listed change.

Canonical kappaS gate audit, every use assigned:
field kappaS = actual saving rate s_i,t, PARTIAL candidate
log regime; kappa_nonneg rate sign; kappa_foc imposed in
predicate, derived only exact log problem; kappa_sum derived
sum of rates, not ownership; consumption (1-s_i)y_i rate use;
issuance ph(invK+invC)=sum s_i y_i amount use; successor
a_i=s_i y_i into stock-flow issuance, omega allocation only;
Strong interior kappa rate interior, Euler imposed not derived;
witness s=1/3; derived coordinates sum/ratio of rates;
BindingPrice translation/sum/ratio rate, own tuple old;
Dated translation dated kappa as rate, dated successor saveStep
survivor; Stochastic/Uniqueness sum of rates; Canonical1793
consumption rate. No use remains unassigned. Supplied outcome
status remains PARTIAL until household problem, income, price
and issuance are same-economy derived. Old
obstruction retained NEGATIVE.

Re-audit. 1257: beta weights are wealth-regime saving weights,
scale-free in saveStep, labour income breaks multiplicativity.
1630/1668: derived kappa is beta under supplied identification,
level not identified from successor, scale fibre remains.
1178: CRRA rate depends sigma/R, log candidate not generic.
1183: desired saving formula, constrained actual zero, Euler
equality false at corner. 1318: kappa pinned only under named
identification, not recovered from successor. 1770: imposed
FOC in Strong, base proportional/normalisation incompatible,
successor conflated. 1771: dated FOC rate plus saveStep x
conflates income shares; wage income not proportional x.
1772: identification inherits conflation. 1773: own tuple
proportional kappa/kappaNorm old formulation, not identified.
1774: Euler finite/interior/CRRA, not canonical rate derivation.
1775: uniqueness/multiplicity at old tuple. 1776: ballot shares,
not omega. 1777: entry/ESC, kappa not derived. 1778: sector/
stability conditional. 1779: stochastic tuple not identified.
Sector work after this audit only.

Same-economy rule audit. Exact primitives/populations/state/
successor/income/price/initial must match before identification:
canonical primitives differ from dated primitives (endowment,
techA/techAc, deltaC, shock, entryCost, sectorTech, floorRule
vs A, alpha, gamma, Lbar, K0, x0, q, a, cap, retainedRate,
floorRate); populations I/G/J vs I/kappa/J only identified by
named translation; canonical state 22 fields vs dated 14;
successor lam-mixing vs pure saveStep; income div*x+endowment
vs x*dividendPool; price normalised/binding vs unit-cost slack
and ph dividend pool; initial canonical path unspecified vs
dated primitive endowment. Kappa correction removes one exact
incompatibility; it does not by itself identify economies.
-/

namespace KappaCompatibilityAudit

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Old common-c proportionality leg, retained for NEGATIVE. -/
def OldKappaLegs {I : Type*} (beta kappaS : I → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i, kappaS i = c * beta i

omit [Fintype I] [Nonempty I] in
/-- Common c is forced to `1/(1+beta i)` at every agent. -/
theorem common_c_forced {beta : I → ℝ} {c : ℝ}
    (hbeta : ∀ i, 0 < beta i)
    (h : ∀ i, beta i / (1 + beta i) = c * beta i) (i : I) :
    c = 1 / (1 + beta i) := by
  have hi := h i
  have h1 : (1 : ℝ) + beta i ≠ 0 := by
    have := hbeta i; positivity
  field_simp at hi ⊢
  nlinarith [hi, hbeta i]

omit [Fintype I] [Nonempty I] in
/-- FOC plus old proportionality forces homogeneous patience. -/
theorem foc_old_forces_homogeneous {beta : I → ℝ} {c : ℝ}
    (hbeta : ∀ i, 0 < beta i)
    (h : ∀ i, beta i / (1 + beta i) = c * beta i)
    (i j : I) : beta i = beta j := by
  have hi := common_c_forced hbeta h i
  have hj := common_c_forced hbeta h j
  rw [hi] at hj
  have h1 : (1 : ℝ) + beta i ≠ 0 := by
    have := hbeta i; positivity
  have h2 : (1 : ℝ) + beta j ≠ 0 := by
    have := hbeta j; positivity
  field_simp at hj
  linarith

omit [Nonempty I] in
/-- Homogeneous boundary: derived common c and normalisation. -/
theorem homogeneous_boundary {beta : I → ℝ} {b : ℝ}
    (hb : 0 < b) (hbeta : ∀ i, beta i = b) :
    OldKappaLegs beta (fun i => beta i / (1 + beta i)) ∧
    (∑ i, beta i / (1 + beta i))
      = (Fintype.card I : ℝ) * (b / (1 + b)) := by
  constructor
  · refine ⟨1 / (1 + b), by positivity, fun i => ?_⟩
    show beta i / (1 + beta i) = 1 / (1 + b) * beta i
    rw [hbeta i]
    field_simp
  · rw [Finset.sum_congr rfl (g := fun _ => b / (1 + b))
      (fun i _ => by rw [hbeta i])]
    simp [Finset.sum_const, nsmul_eq_mul]

/-- **NEGATIVE old formulation.** Heterogeneous beta `1/2, 1`
admits no kappa satisfying both old proportionality and FOC. -/
theorem heterogeneous_old_kappa_NEGATIVE
    {kappaS : Fin 2 → ℝ}
    (hold : OldKappaLegs ![1 / 2, 1] kappaS)
    (hfoc : ∀ i, kappaS i
      = ![1 / 2, 1] i / (1 + ![1 / 2, 1] i)) : False := by
  obtain ⟨c, -, hprop⟩ := hold
  have heq := foc_old_forces_homogeneous
    (beta := ![1 / 2, 1]) (c := c)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [← hfoc i, hprop i]) 0 1
  norm_num at heq

/-- **Headline PARTIAL.** Same dated path carries corrected
heterogeneous FOC kappa every date/agent; old leg obstructed. -/
theorem kappa_compatibility_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t i, (z t).kappa i = par.β i / (1 + par.β i)) ∧
      (∀ t, (∑ i, (z t).kappa i)
        = ∑ i, par.β i / (1 + par.β i)) := by
  obtain ⟨z, hz, -, hkap, -, -⟩ :=
    OnePathCapstone.one_path_capstone_PARTIAL par hbeta hA hα hα1
      hδ hK0 hx0 hx0sum hLbar
  exact ⟨z, hz, hkap, fun t =>
    Finset.sum_congr rfl fun i _ => hkap t i⟩

/-- **Witness.** Headline applied; kappa `1/3`. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧ (z 0).kappa 0 = 1 / 3 := by
  obtain ⟨z, hz, hkap, -⟩ := kappa_compatibility_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  refine ⟨z, hz, ?_⟩
  rw [hkap 0 0]; norm_num [witnessPar]

/-! ## Semantic split: beta, saving rate, ownership weight -/

/-- Actual saving amount `a i = s i * y i`. -/
def savingAmount {I : Type*} (s y : I → ℝ) : I → ℝ :=
  fun i => s i * y i

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Ownership weights sum to one when total saving positive. -/
theorem ownershipWeight_sum {s y : I → ℝ}
    (h : (∑ j, s j * y j) ≠ 0) :
    ∑ i, CanonicalJointTuple.ownershipWeight s y i = 1 := by
  unfold CanonicalJointTuple.ownershipWeight
  rw [← Finset.sum_div]
  exact div_self h

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Ownership weight ratio formula. -/
theorem ownershipWeight_ratio {s y : I → ℝ} {i j : I}
    (hsum : (∑ k, s k * y k) ≠ 0) (_hj : s j * y j ≠ 0) :
    CanonicalJointTuple.ownershipWeight s y i
        / CanonicalJointTuple.ownershipWeight s y j
      = (s i * y i) / (s j * y j) := by
  unfold CanonicalJointTuple.ownershipWeight
  field_simp

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] in
/-- Saving-rate ratio in candidate log two-period regime. -/
theorem log_saving_rate_ratio {beta : I → ℝ} {i j : I}
    (hi : 0 < beta i) (hj : 0 < beta j) :
    (beta i / (1 + beta i)) / (beta j / (1 + beta j))
      = (beta i / beta j) * ((1 + beta j) / (1 + beta i)) := by
  field_simp

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Heterogeneous witness: beta `1/2,1`, rates `1/3,1/2`,
ratio `2/3`, ownership weights at equal income `2/5,3/5`. -/
theorem heterogeneous_semantic_witness :
    (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 ∧
    (1 : ℝ) / (1 + 1) = 1 / 2 ∧
    ((1 / 3 : ℝ) / (1 / 2)) = 2 / 3 ∧
    CanonicalJointTuple.ownershipWeight ![1 / 3, 1 / 2]
        ![1, 1] 0 = 2 / 5 ∧
    CanonicalJointTuple.ownershipWeight ![1 / 3, 1 / 2]
        ![1, 1] 1 = 3 / 5 := by
  norm_num [CanonicalJointTuple.ownershipWeight, Fin.sum_univ_two]

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- `saveStep s x` equals ownership weight exactly in the
income-proportional-to-shares case. -/
theorem saveStep_eq_ownershipWeight_of_income_proportional
    {s x : I → ℝ} {Y : ℝ} (hY : Y ≠ 0) :
    ConstrainedShares.saveStep s x
      = CanonicalJointTuple.ownershipWeight s (fun i => Y * x i) := by
  funext i
  have hden : (∑ j, s j * (Y * x j)) = Y * ∑ j, s j * x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  show s i * x i / ∑ j, s j * x j
      = s i * (Y * x i) / ∑ j, s j * (Y * x j)
  rw [hden, show s i * (Y * x i) = Y * (s i * x i) by ring,
    mul_div_mul_left _ _ hY]

/-- **NEGATIVE conflation.** Income not proportional to shares:
ownership weight `2/5` differs saveStep weight `2/3`, same
saving rates. Successor cannot use saveStep generally. -/
theorem saveStep_conflation_NEGATIVE :
    CanonicalJointTuple.ownershipWeight ![1 / 3, 1 / 2]
        ![1, 1] 0
      ≠ ConstrainedShares.saveStep ![1 / 3, 1 / 2]
          ![3 / 4, 1 / 4] 0 := by
  norm_num [CanonicalJointTuple.ownershipWeight,
    ConstrainedShares.saveStep, Fin.sum_univ_two]

/-- **Exact log regime.** Candidate rate derived from two-period
log problem, composing Stage 1786 log optimum. Not generic. -/
theorem log_two_period_rate_derived {beta Y R c a : ℝ}
    (hbeta : 0 < beta) (hY : 0 < Y) (hR : 0 < R)
    (hc : 0 < c) (ha : 0 < a) (hbud : c + a = Y) :
    Real.log c + beta * Real.log (R * a)
      ≤ Real.log ((1 - beta / (1 + beta)) * Y)
        + beta * Real.log (R * ((beta / (1 + beta)) * Y)) := by
  have h := HouseholdOptimalityDerived.log_optimum hbeta hY hR hc ha hbud
  have e1 : (1 - beta / (1 + beta)) * Y = Y / (1 + beta) := by
    field_simp
    ring
  have e2 : (beta / (1 + beta)) * Y = beta * Y / (1 + beta) := by
    ring
  rw [e1, e2]
  exact h

/-- **NEGATIVE regime conflation.** Log wealth rate `beta=1/2`
differs log two-period income rate `1/3`, same patience. -/
theorem log_regime_conflation_NEGATIVE :
    (1 / 2 : ℝ) ≠ (1 / 2) / (1 + 1 / 2) := by norm_num

/-- CRRA candidate saving rate, Stage 1178 form. -/
noncomputable def crraSavingRate (sigma beta R : ℝ) : ℝ :=
  (beta * R ^ (1 - sigma)) ^ (1 / sigma)

/-- No-borrowing actual saving amount: desired Euler amount
truncated at zero, Stage 1183 semantics. -/
noncomputable def constrainedSavingAmount
    (beta R W y : ℝ) : ℝ :=
  max 0 ((beta * R * W - y) / (R * (1 + beta)))

theorem constrained_saving_zero_of_threshold
    {beta R W y : ℝ} (hR : 0 < R) (hbeta : 0 < beta)
    (h : beta * R * W ≤ y) :
    constrainedSavingAmount beta R W y = 0 := by
  unfold constrainedSavingAmount
  apply max_eq_left
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · positivity


omit [Fintype κ] [Fintype J] in
/-- Stock-flow shares sum to one from simplex stock shares. -/
theorem postIssuanceShares_sum {V lam : ℝ} {a x : I → ℝ}
    (hx : ∑ i, x i = 1) (h : V + ∑ j, a j ≠ 0) :
    ∑ i, CanonicalJointTuple.postIssuanceShares V lam a x i = 1 := by
  unfold CanonicalJointTuple.postIssuanceShares
  rw [← Finset.sum_div]
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ]
  simp [nsmul_eq_mul]
  field_simp [hn, h]
  ring

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Zero total saving separate case: no omega, no div0,
existing shares unchanged when stock value nonzero. -/
theorem postIssuanceShares_zero_saving {V lam : ℝ} {x : I → ℝ}
    (hV : V ≠ 0) :
    CanonicalJointTuple.postIssuanceShares V lam (fun _ => 0) x = x := by
  funext i
  simp [CanonicalJointTuple.postIssuanceShares, hV]

omit [Fintype κ] [Fintype J] in
/-- Nonzero saving decomposition: stock retention plus new
issuance allocation. Omega appears only inside issuance leg. -/
theorem postIssuanceShares_decomposition {V lam : ℝ}
    {s y x : I → ℝ} (hA : (∑ j, s j * y j) ≠ 0)
    (h : V + ∑ j, s j * y j ≠ 0) (i : I) :
    CanonicalJointTuple.postIssuanceShares V lam
        (fun i => s i * y i) x i
      = (V / (V + ∑ j, s j * y j)) * x i
        + ((∑ j, s j * y j) / (V + ∑ j, s j * y j))
          * (lam * CanonicalJointTuple.ownershipWeight s y i
            + (1 - lam) / (Fintype.card I : ℝ)) := by
  unfold CanonicalJointTuple.postIssuanceShares
    CanonicalJointTuple.ownershipWeight
  field_simp
  ring

/-- **NEGATIVE omega transition.** Existing stock dominates:
post-issuance share differs omega despite equal saving. -/
theorem omega_not_transition_NEGATIVE :
    CanonicalJointTuple.postIssuanceShares 10 1
        ![1, 1] ![1, 0] 0
      ≠ CanonicalJointTuple.ownershipWeight ![1, 1] ![1, 1] 0 := by
  norm_num [CanonicalJointTuple.postIssuanceShares,
    CanonicalJointTuple.ownershipWeight, Fin.sum_univ_two]


/-- Governing heterogeneous witness: beta `1/2,1/4`, candidate
log rates `1/3,1/5`, rate/patience ratios `2/3,4/5`, and
saving-rate ratio `5/3`. -/
theorem governing_heterogeneous_witness :
    (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 ∧
    (1 / 4 : ℝ) / (1 + 1 / 4) = 1 / 5 ∧
    ((1 / 3 : ℝ) / (1 / 2)) = 2 / 3 ∧
    ((1 / 5 : ℝ) / (1 / 4)) = 4 / 5 ∧
    ((1 / 3 : ℝ) / (1 / 5)) = 5 / 3 := by
  norm_num


end KappaCompatibilityAudit

#print axioms KappaCompatibilityAudit.common_c_forced
#print axioms KappaCompatibilityAudit.foc_old_forces_homogeneous
#print axioms KappaCompatibilityAudit.homogeneous_boundary
#print axioms KappaCompatibilityAudit.heterogeneous_old_kappa_NEGATIVE
#print axioms KappaCompatibilityAudit.kappa_compatibility_PARTIAL
#print axioms KappaCompatibilityAudit.witness_concrete
#print axioms KappaCompatibilityAudit.ownershipWeight_sum
#print axioms KappaCompatibilityAudit.ownershipWeight_ratio
#print axioms KappaCompatibilityAudit.log_saving_rate_ratio
#print axioms KappaCompatibilityAudit.heterogeneous_semantic_witness
#print axioms
  KappaCompatibilityAudit.saveStep_eq_ownershipWeight_of_income_proportional
#print axioms KappaCompatibilityAudit.saveStep_conflation_NEGATIVE
#print axioms KappaCompatibilityAudit.log_two_period_rate_derived
#print axioms KappaCompatibilityAudit.log_regime_conflation_NEGATIVE
#print axioms KappaCompatibilityAudit.constrained_saving_zero_of_threshold
#print axioms KappaCompatibilityAudit.postIssuanceShares_sum
#print axioms KappaCompatibilityAudit.postIssuanceShares_zero_saving
#print axioms KappaCompatibilityAudit.postIssuanceShares_decomposition
#print axioms KappaCompatibilityAudit.omega_not_transition_NEGATIVE
#print axioms KappaCompatibilityAudit.governing_heterogeneous_witness
