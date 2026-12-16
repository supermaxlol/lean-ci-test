/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance
import StateContingentComputeGovernance
import StochasticEconomy

/-!
# Stage 1341: StochasticGovernedEconomy
**Results.** The governance successor and the stochastic economic
successor are joined in one product kernel on shock-governance
pairs. The economic leg is a Stage 1040 stochastic kernel on the
shock space; the governance leg is the Stage 1287 adoption kernel
`MarkovGovernance.kernelOf`. Their product is proved stochastic,
both marginals are recovered exactly, and one-step expectations of
shock-only and governance-only quantities factor through the
corresponding marginal kernel. The headline theorem takes one
adoption rule and continuation value from the Stage 1287 mixed
stationary voting equilibrium and shows, at that same rule, that
the joint kernel is stochastic, that every positive-probability
joint successor is constitution-compatible in the sense below,
that the governance kernel carries an invariant law, that the
expected successor capital quantity lies between supplied floors
and caps, and that the dated contingent rule of Stage 1235 is
nonanticipating. Sufficient conditions for compatibility are
derived from menu-shock coherence of the issuance low rule and
quota. Three NEGATIVE boundaries are retained: compatibility does
not follow from stochasticity alone (an incompatible successor can
carry positive joint probability), there is no continuation value
at discount factor one, and an invariant law is not an equilibrium.

**Built on.** Stage 1235 `StateContingentComputeGovernance`
(contingent constitution, dated rule, emergency sunset), Stage 1287 `MarkovGovernance` (mixed stationary
voting equilibrium existence, invariant law of an equilibrium
kernel, beats-not-both-ways, stationary value uniqueness, pure
status-quo equilibrium, and its NEGATIVEs), and Stage 1040
`StochasticEconomy` (stochastic kernels, expectation algebra). No leg proved in those
stages is re-proved here; this stage composes them.

**Status: PARTIAL.** Supplied: the shock space, governance state
space and holder set; the economic kernel and its stochasticity;
the agenda proposal, state-dependent weights and quotas, payoffs
and discount factor; the contingent constitution and the menu
embedding of governance states into constitutions; the successor
capital quantity and its floor and cap; and, as the named
remainder `SupportCompatibility`, the requirement that every
positive-probability joint successor realise the contingent
constitution's issuance low rule and quota at the realised shock,
for every adoption rule in the unit interval. Derived here: the
product kernel and its stochasticity, both marginals, expectation
factorisation and bounds, sufficient coherence conditions for
compatibility, the joined headline at one equilibrium adoption
rule, and the explicit witness. Open gap: deriving
`SupportCompatibility` itself from primitives — that is, showing
the agenda, the menu embedding and the shock kernel cannot
jointly realise an incompatible successor — is not proved and is
false without further restrictions, by the first NEGATIVE below.

**Not claimed.** Governance and clearing successors commute
automatically; compatibility at zero-probability successors or in
fields other than low rule and quota; derivation of the economic
kernel from clearing or of payoffs from budgets; uniqueness or
attraction of the invariant law; any empirical claim.
-/

namespace StochasticGovernedEconomy

variable {S G I : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype I] [DecidableEq I] [Nonempty I]

/-- The joint successor kernel on shock-governance pairs: the
economic shock moves by the supplied kernel `P` and, independently
in the product construction, the governance state moves by the
Stage 1287 adoption kernel of the agenda `prop` at adoption rule
`p`. Independence is a modelling choice of this stage, named in
the note; correlation between shock and adoption beyond the
state-dependence already in `p`, weights and quotas is not
modelled. -/
def jointKernel (P : S → S → ℝ) (prop : G → G) (p : G → ℝ) :
    (S × G) → (S × G) → ℝ :=
  fun (x : S × G) (y : S × G) =>
    P x.1 y.1 * MarkovGovernance.kernelOf prop p x.2 y.2

/-- The data of a stochastic governed economy. Every field is
supplied; nothing in this record is derived. The contingent
constitution is the Stage 1235 object, the menu embedding places
each governance state in the constitution space so that realised
and adopted constitutions can be compared field by field, and the
successor capital quantity is the economic quantity whose
expectation the headline bounds. -/
structure Data (S : Type*) (G : Type*) (I : Type*) where
  econKernel : S → S → ℝ
  prop : G → G
  weights : G → I → ℝ
  quota : G → ℝ
  pay : G → I → ℝ
  beta : ℝ
  contingent : StateContingentComputeGovernance.ContingentConstitution S I
  constitutionOf : G → ComputeConstitutionalAmendments.Constitution
  capitalNext : S → G → ℝ

/-- Constitution compatibility of one joint successor: the
constitution adopted at the successor governance state agrees, in
issuance low rule and in quota, with the contingent constitution
realised at the successor shock. Only these two fields are
compared; audit budget, vote cap, attestation parameters and
version are deliberately not claimed to agree. -/
def SuccessorCompatible (d : Data S G I) (s' : S) (c' : G) : Prop :=
  (d.constitutionOf c').lo = (d.contingent.rule s').lo ∧
    (d.constitutionOf c').quota = (d.contingent.rule s').quota

/-- Compatibility at an adoption rule: every joint successor
reached with positive probability from any current pair is
constitution-compatible. Zero-probability successors are
unconstrained, which is exactly the strength the product kernel
can support. -/
def Compatible (d : Data S G I) (p : G → ℝ) : Prop :=
  ∀ (s : S) (c : G) (s' : S) (c' : G),
    0 < jointKernel d.econKernel d.prop p (s, c) (s', c') →
      SuccessorCompatible d s' c'

/-- The named supplied remainder of this stage: compatibility
holds at every adoption rule taking values in the unit interval.
The headline consumes this interface at the equilibrium adoption
rule produced by Stage 1287, whose identity is not known before
existence is invoked, so the interface is quantified over rules.
Deriving it from the agenda, menu and shock kernel is the open
gap; the NEGATIVE below shows it cannot be derived from
stochasticity alone. -/
def SupportCompatibility (d : Data S G I) : Prop :=
  ∀ (p : G → ℝ), (∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) →
    Compatible d p

omit [Nonempty G] in
/-- The Stage 1287 adoption kernel is a Stage 1040 stochastic
kernel whenever the adoption rule lies in the unit interval. This
is the governance marginal of the joint kernel, stated in the
Stage 1040 language so the expectation algebra of that stage
applies to it directly. -/
theorem govKernel_stochastic (prop : G → G) (p : G → ℝ)
    (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) :
    StochasticEconomy.Stochastic
      (MarkovGovernance.kernelOf prop p) := by
  constructor
  · intro c c'
    unfold MarkovGovernance.kernelOf
    have h1 : 0 ≤ p c := (hp c).1
    have h2 : 0 ≤ 1 - p c := by
      have hle : p c ≤ 1 := (hp c).2
      linarith
    split_ifs <;> linarith
  · intro c
    unfold MarkovGovernance.kernelOf
    rw [Finset.sum_add_distrib]
    simp

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- Every entry of the joint kernel is non-negative when the
economic kernel is stochastic and the adoption rule lies in the
unit interval: a product of two non-negative transition weights. -/
theorem jointKernel_nonneg (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (x : S × G) (y : S × G) :
    0 ≤ jointKernel P prop p x y := by
  unfold jointKernel
  exact mul_nonneg (hP.1 x.1 y.1)
    ((govKernel_stochastic (G := G) prop p hp).1 x.2 y.2)

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- Each row of the joint kernel sums to one: the double sum over
successor pairs factorises into the economic row sum and the
governance row sum, each of which is one. -/
theorem jointKernel_row_sum (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (x : S × G) :
    ∑ y : S × G, jointKernel P prop p x y = 1 := by
  have hgov : ∀ (c : G),
      ∑ c' : G, MarkovGovernance.kernelOf prop p c c' = 1 :=
    (govKernel_stochastic (G := G) prop p hp).2
  unfold jointKernel
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum, hgov, mul_one]
  exact hP.2 x.1

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- The joint kernel is a stochastic kernel in the Stage 1040
sense. This is the sense in which the governance successor is
compatible with the stochastic economic successor at the level of
transition weights: one kernel on pairs, with both successors
drawn together. -/
theorem jointKernel_stochastic (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) :
    StochasticEconomy.Stochastic (jointKernel P prop p) :=
  ⟨jointKernel_nonneg (S := S) (G := G) P hP prop p hp,
    jointKernel_row_sum (S := S) (G := G) P hP prop p hp⟩

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [Nonempty G] in
/-- No third branch: a successor governance state that is neither
the status quo nor the agenda proposal is reached with joint
probability zero, whatever the shock does. The governance
successor support is exactly the two-point adoption support. -/
theorem jointKernel_apply_of_neither (P : S → S → ℝ)
    (prop : G → G) (p : G → ℝ) (s : S) (c : G) (s' : S)
    (c' : G) (h1 : c' ≠ prop c) (h2 : c' ≠ c) :
    jointKernel P prop p (s, c) (s', c') = 0 := by
  unfold jointKernel MarkovGovernance.kernelOf
  simp [h1, h2]

omit [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- The economic marginal of the joint kernel is the economic
kernel: summing the joint weight over successor governance
states returns the shock transition weight exactly. Governance
does not distort shock frequencies in the product construction. -/
theorem jointKernel_marginal_econ (P : S → S → ℝ)
    (prop : G → G) (p : G → ℝ)
    (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (s : S) (c : G) (s' : S) :
    ∑ c' : G, jointKernel P prop p (s, c) (s', c') = P s s' := by
  have hgov : ∑ c' : G, MarkovGovernance.kernelOf prop p c c' = 1 :=
    (govKernel_stochastic (G := G) prop p hp).2 c
  unfold jointKernel
  dsimp only
  rw [← Finset.mul_sum, hgov, mul_one]

omit [DecidableEq S] [Nonempty S] [Fintype G] [Nonempty G] in
/-- The governance marginal of the joint kernel is the adoption
kernel: summing the joint weight over successor shocks returns
the adoption transition weight exactly, provided the economic
kernel is stochastic. Shocks do not distort adoption frequencies
in the product construction. -/
theorem jointKernel_marginal_gov (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (c : G) (c' : G) (s : S) :
    ∑ s' : S, jointKernel P prop p (s, c) (s', c') =
      MarkovGovernance.kernelOf prop p c c' := by
  unfold jointKernel
  dsimp only
  rw [← Finset.sum_mul, hP.2 s, one_mul]

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- Expectations of shock-only quantities under the joint kernel
factor through the economic kernel: governance is irrelevant to
the expected value of a function of the successor shock alone. -/
theorem joint_expect_econ (P : S → S → ℝ) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (f : S → ℝ) (s : S) (c : G) :
    StochasticEconomy.expect (jointKernel P prop p)
        (fun (y : S × G) => f y.1) (s, c) =
      StochasticEconomy.expect P f s := by
  have hgov : ∀ (c₀ : G),
      ∑ c' : G, MarkovGovernance.kernelOf prop p c₀ c' = 1 :=
    (govKernel_stochastic (G := G) prop p hp).2
  unfold StochasticEconomy.expect jointKernel
  rw [Fintype.sum_prod_type]
  dsimp only
  refine Finset.sum_congr rfl fun (s' : S) (_ : s' ∈ Finset.univ) => ?_
  rw [Finset.sum_congr rfl (g := fun (c' : G) =>
      (P s s' * f s') * MarkovGovernance.kernelOf prop p c c')
    (fun (c' : G) (_ : c' ∈ Finset.univ) => by ring),
    ← Finset.mul_sum, hgov c, mul_one]

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- Expectations of governance-only quantities under the joint
kernel factor through the adoption kernel: the shock is
irrelevant to the expected value of a function of the successor
governance state alone. -/
theorem joint_expect_gov (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (g : G → ℝ) (s : S) (c : G) :
    StochasticEconomy.expect (jointKernel P prop p)
        (fun (y : S × G) => g y.2) (s, c) =
      StochasticEconomy.expect
        (MarkovGovernance.kernelOf prop p) g c := by
  unfold StochasticEconomy.expect jointKernel
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  refine Finset.sum_congr rfl fun (c' : G) (_ : c' ∈ Finset.univ) => ?_
  rw [Finset.sum_congr rfl (g := fun (s' : S) =>
      (MarkovGovernance.kernelOf prop p c c' * g c') * P s s')
    (fun (s' : S) (_ : s' ∈ Finset.univ) => by ring),
    ← Finset.mul_sum, hP.2 s, mul_one]

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- The Stage 1040 expectation algebra applies to the joint
kernel: constants are preserved. Cited, not re-proved. -/
theorem joint_expect_const (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (k : ℝ) (x : S × G) :
    StochasticEconomy.expect (jointKernel P prop p)
        (fun (_ : S × G) => k) x = k :=
  StochasticEconomy.expect_const (S := S × G)
    (jointKernel_stochastic (S := S) (G := G) P hP prop p hp) k x

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- Monotonicity of joint expectation, by Stage 1040 applied to
the joint kernel. -/
theorem joint_expect_mono (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (f : S × G → ℝ) (g : S × G → ℝ)
    (h : ∀ (y : S × G), f y ≤ g y) (x : S × G) :
    StochasticEconomy.expect (jointKernel P prop p) f x ≤
      StochasticEconomy.expect (jointKernel P prop p) g x :=
  StochasticEconomy.expect_mono (S := S × G)
    (jointKernel_stochastic (S := S) (G := G) P hP prop p hp) h x

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- A pointwise cap on a successor quantity caps its joint
expectation, by Stage 1040 `expect_le_max` on the joint kernel. -/
theorem joint_expect_le_of_le (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (f : S × G → ℝ) (M : ℝ)
    (hM : ∀ (y : S × G), f y ≤ M) (x : S × G) :
    StochasticEconomy.expect (jointKernel P prop p) f x ≤ M :=
  StochasticEconomy.expect_le_max (S := S × G)
    (jointKernel_stochastic (S := S) (G := G) P hP prop p hp) hM x

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- A pointwise floor on a successor quantity floors its joint
expectation, from monotonicity against the constant floor. -/
theorem joint_expect_ge_of_ge (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (f : S × G → ℝ) (m : ℝ)
    (hm : ∀ (y : S × G), m ≤ f y) (x : S × G) :
    m ≤ StochasticEconomy.expect (jointKernel P prop p) f x := by
  have hmono := joint_expect_mono (S := S) (G := G) P hP prop p hp
    (fun (_ : S × G) => m) f hm x
  rwa [joint_expect_const (S := S) (G := G) P hP prop p hp m x]
    at hmono

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [Nonempty G] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Sufficient condition for the supplied interface, derived:
if the menu embedding and the contingent rule agree in issuance
low rule and quota at every governance state and every shock,
then support compatibility holds at every adoption rule. This is
strong — it asks for agreement even at unreachable pairs — and
the headline needs only the weaker supplied interface; the point
is that the interface is dischargeable from coherence conditions
on the menu, not an empty assumption. -/
theorem supportCompatibility_of_coherence (d : Data S G I)
    (hlo : ∀ (c : G) (s : S),
      (d.constitutionOf c).lo = (d.contingent.rule s).lo)
    (hq : ∀ (c : G) (s : S),
      (d.constitutionOf c).quota = (d.contingent.rule s).quota) :
    SupportCompatibility d :=
  fun (p : G → ℝ) (_ : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (s : S) (c : G) (s' : S) (c' : G)
    (_ : 0 < jointKernel d.econKernel d.prop p (s, c) (s', c')) =>
    ⟨hlo c' s', hq c' s'⟩

omit [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- A positive-probability joint successor forces both marginal
weights to be positive: the shock transition and the adoption
transition each carry positive weight. Compatibility therefore
only ever constrains successors that both legs can reach. -/
theorem pos_joint_imp_pos_marginals (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (prop : G → G)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (s : S) (c : G) (s' : S) (c' : G)
    (hpos : 0 < jointKernel P prop p (s, c) (s', c')) :
    0 < P s s' ∧
      0 < MarkovGovernance.kernelOf prop p c c' := by
  unfold jointKernel at hpos
  have h1 : 0 ≤ P s s' := hP.1 s s'
  have h2 : 0 ≤ MarkovGovernance.kernelOf prop p c c' :=
    (govKernel_stochastic (G := G) prop p hp).1 c c'
  constructor
  · by_contra hcon
    push Not at hcon
    have heq : P s s' = 0 := le_antisymm hcon h1
    rw [heq, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hcon
    push Not at hcon
    have heq : MarkovGovernance.kernelOf prop p c c' = 0 :=
      le_antisymm hcon h2
    rw [heq, mul_zero] at hpos
    exact lt_irrefl 0 hpos

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The dated contingent rule is nonanticipating along any
declared-shock path (Stage 1235 `contingent_rule_validity`,
proved here by unfolding `datedRule`, since citing that
conjunction leaves its unused closed-run leg's universe
levels undetermined): agreement of declared shocks up to a
date gives agreement of realised constitutions up to that date.
In the joined economy this says the constitution in force never
depends on shocks not yet realised. -/
theorem dated_rule_nonanticipating (d : Data S G I)
    (_c0 : ComputeConstitutionalAmendments.Constitution)
    (w : I → ℝ) (_hw : ∀ (i : I), 0 ≤ w i) (_T : Finset I)
    (σ : ℕ → S) (σ' : ℕ → S) (t : ℕ)
    (hagree : ∀ (k : ℕ), k ≤ t → σ k = σ' k)
    (k : ℕ) (hk : k ≤ t) :
    StateContingentComputeGovernance.datedRule d.contingent σ k =
      StateContingentComputeGovernance.datedRule d.contingent σ' k := by
  unfold StateContingentComputeGovernance.datedRule
  rw [hagree k hk]

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Version accounting and the realised issuance low rule along a
declared-shock path (Stage 1235, by unfolding `datedRule`
for the same universe reason): when every contingent
rule carries the contingent version, the dated rule carries it at
every date and its low rule is the contingent low rule at the
declared shock. -/
theorem dated_rule_version_and_lam (d : Data S G I)
    (_c0 : ComputeConstitutionalAmendments.Constitution)
    (w : I → ℝ) (_hw : ∀ (i : I), 0 ≤ w i) (_T : Finset I)
    (hvers : ∀ (s : S),
      (d.contingent.rule s).version = d.contingent.version)
    (σ : ℕ → S) (t : ℕ) :
    StateContingentComputeGovernance.datedRule d.contingent σ t =
        d.contingent.rule (σ t) ∧
      (StateContingentComputeGovernance.datedRule
          d.contingent σ t).version = d.contingent.version ∧
      StateContingentComputeGovernance.contingentLam
          d.contingent (σ t) =
        (StateContingentComputeGovernance.datedRule
          d.contingent σ t).lo :=
  ⟨rfl, hvers (σ t), rfl⟩

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty I] in
/-- Emergency sunset, cited from Stage 1235
`emergency_powers_form`: once the good shock is declared at every
date from some date on, the dated rule is the good-shock
constitution from that date on, quota included. Contingent
relaxation therefore does not persist past the declared emergency
in the joined economy. -/
theorem emergency_sunset (d : Data S G I) (w : I → ℝ)
    (hw : ∀ (i : I), 0 ≤ w i) (b : S) (g : S) (T : Finset I)
    (σ : ℕ → S) (T0 : ℕ)
    (hσ : ∀ (t : ℕ), T0 ≤ t → σ t = g) (t : ℕ) (ht : T0 ≤ t) :
    StateContingentComputeGovernance.datedRule d.contingent σ t =
        d.contingent.rule g ∧
      (StateContingentComputeGovernance.datedRule
          d.contingent σ t).quota = (d.contingent.rule g).quota :=
  (StateContingentComputeGovernance.emergency_powers_form
    (S := S) (ι := I) d.contingent w hw b g T).2.2.2.2.2.1 σ T0 hσ
    t ht

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty I] in
/-- At quotas at least one half, the proposal and the status quo
cannot both beat each other at the same payoff, cited from Stage
1287. In the joined economy this is what keeps the adoption rule
well-defined state by state along the shock process. -/
theorem beats_not_both_ways_joint (d : Data S G I)
    (hw : ∀ (c : G) (i : I), 0 ≤ d.weights c i)
    (hq : ∀ (c : G), 1 / 2 ≤ d.quota c) (c : G) :
    ¬ (MarkovGovernance.BeatsG d.weights d.quota d.pay
          (d.prop c) c ∧
        MarkovGovernance.StatusQuoBeats d.weights d.quota d.prop
          d.pay c) :=
  MarkovGovernance.beats_not_both_ways (G := G) (I := I)
    (w := d.weights) (q := d.quota) (prop := d.prop)
    (pay := d.pay) hw hq c

omit [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- The continuation value at any fixed adoption rule exists, is
unique, and is the limit of value iteration, cited from Stage
1287. The value leg of the joined economy is therefore pinned
down once the adoption rule is. -/
theorem stationary_value_unique_joint (d : Data S G I)
    (hβ : 0 ≤ d.beta) (hβ1 : d.beta < 1) (p : G → ℝ)
    (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : G → I → ℝ,
      V = MarkovGovernance.valueOp d.prop d.pay d.beta p V ∧
        (∀ W : G → I → ℝ,
          W = MarkovGovernance.valueOp d.prop d.pay d.beta p W →
            W = V) ∧
        ∀ V0 : G → I → ℝ,
          Filter.Tendsto
            (fun (n : ℕ) =>
              (MarkovGovernance.valueOp d.prop d.pay d.beta p)^[n] V0)
            Filter.atTop (nhds V) :=
  MarkovGovernance.stationary_value_exists_unique (G := G) (I := I)
    d.prop d.pay hβ hβ1 (p := p) hp

omit [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- Pure equilibrium at a status-quo agenda, cited from Stage
1287: if the agenda only ever proposes the status quo, never
adopting is a stationary voting equilibrium. Pure existence
beyond stated conditions remains open. -/
theorem pure_status_quo_equilibrium (d : Data S G I)
    (hw : ∀ (c : G) (i : I), 0 ≤ d.weights c i)
    (hq : ∀ (c : G), 0 ≤ d.quota c)
    (hβ : 0 ≤ d.beta) (hβ1 : d.beta < 1) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quota id d.pay d.beta,
      ∀ (c : G), eq.p c = 0 :=
  MarkovGovernance.pure_equilibrium_of_prop_id (G := G) (I := I)
    (w := d.weights) (q := d.quota) (pay := d.pay) (β := d.beta)
    hw hq hβ hβ1

omit [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq S] [Nonempty S] [Nonempty G] in
/-- The expected successor capital quantity under the joint
kernel lies between any supplied floor and cap that bound it
pointwise. This is the economic quantity leg of the headline,
proved separately so its hypotheses are visible: the floor and
cap are supplied bounds on `capitalNext`, not derived from
clearing. -/
theorem capital_expectation_between (d : Data S G I)
    (hP : StochasticEconomy.Stochastic d.econKernel)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1)
    (m : ℝ) (M : ℝ)
    (hm : ∀ (s : S) (c : G), m ≤ d.capitalNext s c)
    (hM : ∀ (s : S) (c : G), d.capitalNext s c ≤ M)
    (s : S) (c : G) :
    m ≤ StochasticEconomy.expect
          (jointKernel d.econKernel d.prop p)
          (fun (y : S × G) => d.capitalNext y.1 y.2) (s, c) ∧
      StochasticEconomy.expect
          (jointKernel d.econKernel d.prop p)
          (fun (y : S × G) => d.capitalNext y.1 y.2) (s, c) ≤ M :=
  ⟨joint_expect_ge_of_ge (S := S) (G := G) d.econKernel hP d.prop
      p hp (fun (y : S × G) => d.capitalNext y.1 y.2) m
      (fun (y : S × G) => hm y.1 y.2) (s, c),
    joint_expect_le_of_le (S := S) (G := G) d.econKernel hP d.prop
      p hp (fun (y : S × G) => d.capitalNext y.1 y.2) M
      (fun (y : S × G) => hM y.1 y.2) (s, c)⟩

omit [DecidableEq S] [Nonempty S] [Nonempty I] in
/-- **Headline: one stochastic governed economy.** Under
non-negative weights, quotas at least one half, a discount factor
in the unit interval, bounded payoffs, a stochastic economic
kernel, the named supplied interface `SupportCompatibility`, and
supplied floor and cap bounds on the successor capital quantity,
there is a single Stage 1287 mixed stationary voting equilibrium
whose adoption rule simultaneously: makes the joint
shock-governance kernel stochastic; is constitution-compatible at
every positive-probability joint successor; carries an invariant
law for the governance kernel; keeps the expected successor
capital quantity between floor and cap from every current pair;
and sits alongside a nonanticipating dated contingent rule. All
legs are at the same equilibrium tuple. What is not derived is
`SupportCompatibility` itself and the economic kernel; both are
named supplied remainders, and the first NEGATIVE below shows the
former cannot be dropped. -/
theorem stochastic_governed_economy_exists (d : Data S G I)
    (hw : ∀ (c : G) (i : I), 0 ≤ d.weights c i)
    (hq : ∀ (c : G), 1 / 2 ≤ d.quota c)
    (hβ : 0 ≤ d.beta) (hβ1 : d.beta < 1)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (c : G) (i : I), |d.pay c i| ≤ B)
    (hP : StochasticEconomy.Stochastic d.econKernel)
    (hcompat : SupportCompatibility d)
    (m : ℝ) (M : ℝ)
    (hm : ∀ (s : S) (c : G), m ≤ d.capitalNext s c)
    (hM : ∀ (s : S) (c : G), d.capitalNext s c ≤ M) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quota d.prop d.pay d.beta,
      StochasticEconomy.Stochastic
          (jointKernel d.econKernel d.prop eq.p) ∧
        Compatible d eq.p ∧
        (∃ μ : G → ℝ, MarkovStationary.Law μ ∧
          InvariantLaws.Stationary
            (MarkovGovernance.kernelOf d.prop eq.p) μ) ∧
        (∀ (s : S) (c : G),
          m ≤ StochasticEconomy.expect
                (jointKernel d.econKernel d.prop eq.p)
                (fun (y : S × G) => d.capitalNext y.1 y.2) (s, c) ∧
            StochasticEconomy.expect
                (jointKernel d.econKernel d.prop eq.p)
                (fun (y : S × G) => d.capitalNext y.1 y.2)
                (s, c) ≤ M) ∧
        (∀ (σ : ℕ → S) (σ' : ℕ → S) (t : ℕ),
          (∀ (k : ℕ), k ≤ t → σ k = σ' k) →
            ∀ (k : ℕ), k ≤ t →
              StateContingentComputeGovernance.datedRule
                  d.contingent σ k =
                StateContingentComputeGovernance.datedRule
                  d.contingent σ' k) := by
  obtain ⟨eq⟩ := MarkovGovernance.mixed_stationary_equilibrium_exists
    (G := G) (I := I) (w := d.weights) (q := d.quota)
    (prop := d.prop) (pay := d.pay) (β := d.beta) hw hq hβ hβ1 B
    hB0 hB
  refine ⟨eq,
    jointKernel_stochastic (S := S) (G := G) d.econKernel hP d.prop
      eq.p eq.p_mem,
    hcompat eq.p eq.p_mem,
    MarkovGovernance.invariant_law_of_equilibrium (G := G) (I := I)
      (w := d.weights) (q := d.quota) (prop := d.prop)
      (pay := d.pay) (β := d.beta) eq,
    fun (s : S) (c : G) =>
      capital_expectation_between (S := S) (G := G) (I := I) d hP
        eq.p eq.p_mem m M hm hM s c,
    fun (σ : ℕ → S) (σ' : ℕ → S) (t : ℕ)
      (hagree : ∀ (k : ℕ), k ≤ t → σ k = σ' k)
      (k : ℕ) (hk : k ≤ t) => by
      obtain ⟨g0⟩ : Nonempty G := inferInstance
      exact dated_rule_nonanticipating (S := S) (G := G) (I := I) d
        (d.constitutionOf g0)
        (fun (_ : I) => 0) (fun (_ : I) => le_refl 0) ∅ σ σ' t
        hagree k hk⟩

/-- **NEGATIVE: compatibility does not follow from stochasticity
alone.** Two shocks, two governance states, a swapping agenda,
certain adoption, and a contingent rule whose low rule at the
successor shock differs from the adopted constitution's: the
incompatible joint successor carries probability one half. The
supplied interface in the headline therefore cannot be dropped,
and deriving it needs restrictions on the agenda, menu or shock
kernel that this stage does not impose. -/
theorem negative_incompatible_successor_positive_prob :
    ∃ d : Data (Fin 2) (Fin 2) (Fin 2),
      StochasticEconomy.Stochastic d.econKernel ∧
        (∀ (c : Fin 2),
          (fun (_ : Fin 2) => (1 : ℝ)) c ∈ Set.Icc (0 : ℝ) 1) ∧
        0 < jointKernel d.econKernel d.prop
            (fun (_ : Fin 2) => 1) (0, 0) (1, 1) ∧
        ¬ SuccessorCompatible d 1 1 := by
  refine ⟨⟨fun (_ : Fin 2) (_ : Fin 2) => 1 / 2,
      fun (c : Fin 2) => 1 - c,
      fun (_ : Fin 2) (_ : Fin 2) => 1 / 2,
      fun (_ : Fin 2) => 1 / 2,
      fun (_ : Fin 2) (_ : Fin 2) => 0,
      1 / 2,
      ⟨fun (s : Fin 2) =>
          ⟨(s.val : ℝ) / 2, 1 / 2, 2 / 3, 1, 1, 1, 1, 0⟩,
        fun (_ : Fin 2) => {0}, 0⟩,
      fun (_ : Fin 2) => ⟨0, 1 / 2, 2 / 3, 1, 1, 1, 1, 0⟩,
      fun (s : Fin 2) (_ : Fin 2) => (s.val : ℝ) + 1⟩,
    ⟨fun (_ : Fin 2) (_ : Fin 2) => by norm_num,
      fun (_ : Fin 2) => by
        rw [Fin.sum_univ_two]
        norm_num⟩,
    fun (_ : Fin 2) => ⟨zero_le_one, le_refl 1⟩, ?_, ?_⟩
  · unfold jointKernel MarkovGovernance.kernelOf
    dsimp only
    norm_num
  · intro hcon
    have hlo := hcon.1
    dsimp only at hlo
    norm_num at hlo

/-- **NEGATIVE: no universal compatibility.** It is false that
every stochastic economic kernel and every adoption rule in the
unit interval are automatically constitution-compatible. This is
the quantified form of the previous exhibit and is the exact
reason `SupportCompatibility` appears as a supplied interface in
the headline rather than a derived leg. -/
theorem negative_no_universal_compatibility :
    ¬ ∀ d : Data (Fin 2) (Fin 2) (Fin 2),
      StochasticEconomy.Stochastic d.econKernel →
        ∀ (p : Fin 2 → ℝ),
          (∀ (c : Fin 2), p c ∈ Set.Icc (0 : ℝ) 1) →
            Compatible d p := by
  intro huniv
  obtain ⟨d, hP, hp, hpos, hbad⟩ :=
    negative_incompatible_successor_positive_prob
  exact hbad (huniv d hP (fun (_ : Fin 2) => 1) hp 0 0 1 1 hpos)

omit [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- **NEGATIVE: no continuation value at discount factor one,**
cited from Stage 1287. The discount strengthening in the
headline is essential in the joined economy exactly as in the
governance leg alone; shocks do not restore a value at unit
discount. -/
theorem negative_beta_one_no_value (d : Data S G I)
    (p : G → ℝ) (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ∃ V : G → I → ℝ,
      V = MarkovGovernance.valueOp d.prop (fun (_ : G) (_ : I) => 1)
        1 p V :=
  MarkovGovernance.beta_one_no_value (G := G) (I := I) d.prop p hp

/-- **NEGATIVE: an invariant law is not an equilibrium,** cited
from Stage 1287. The invariant-law leg of the headline is a
consequence of the equilibrium, not a substitute for it: a
stationary law can coexist with a decisive coalition that strictly
prefers another constitution while adoption never moves. -/
theorem negative_invariant_law_not_equilibrium :
    MarkovStationary.Law (fun (_ : Fin 2) => (1 : ℝ) / 2) ∧
      InvariantLaws.Stationary
        (MarkovGovernance.kernelOf (fun (c : Fin 2) => 1 - c)
          (fun (_ : Fin 2) => 0))
        (fun (_ : Fin 2) => (1 : ℝ) / 2) ∧
      MarkovGovernance.BeatsG (fun (_ : Fin 2) (_ : Fin 2) => 1)
        (fun (_ : Fin 2) => 1 / 2)
        (fun (c : Fin 2) (_ : Fin 2) => if c = 0 then 0 else 1)
        1 0 := by
  obtain ⟨hlaw, hstat, -⟩ :=
    MarkovGovernance.invariant_law_not_equilibrium
  refine ⟨hlaw, hstat, Finset.univ, ?_, ?_⟩
  · unfold VotingPower.Decisive VotingPower.weight
    simp only [Fin.sum_univ_two]
    norm_num
  · intro i _
    norm_num

/-- The witness constitution at a governance state: low rule and
quota fixed at one half, audit budget and version varying with
the state so the witness is not a constant menu in every field.
Compatibility in the witness is through the two compared fields,
exactly as the definition requires. -/
noncomputable def witnessConstitutionOf (c : Fin 2) :
    ComputeConstitutionalAmendments.Constitution :=
  ⟨1 / 2, 1 / 2, 2 / 3, 1, (c.val : ℝ) + 2, 2, 2, c.val + 1⟩

/-- The witness contingent rule at a shock: low rule and quota
fixed at one half, audit budget and version varying with the
shock. The declaring coalition is holder zero at each shock. -/
noncomputable def witnessContingent :
    StateContingentComputeGovernance.ContingentConstitution
      (Fin 2) (Fin 2) :=
  ⟨fun (s : Fin 2) =>
      ⟨1 / 2, 1 / 2, 2 / 3, 1, (s.val : ℝ) + 1, 1, 1, s.val⟩,
    fun (_ : Fin 2) => {0}, 0⟩

/-- The explicit witness economy: two shocks with uniform
transitions, two governance states with a status-quo agenda,
equal weights, quotas one half, payoff equal to the governance
state index, discount one half, and successor capital one plus
the successor shock index. Every headline hypothesis is verified
numerically below; nothing is vacuous and the shock, payoff and
capital components are non-degenerate. -/
noncomputable def witnessData : Data (Fin 2) (Fin 2) (Fin 2) where
  econKernel := fun (_ : Fin 2) (_ : Fin 2) => 1 / 2
  prop := id
  weights := fun (_ : Fin 2) (_ : Fin 2) => 1 / 2
  quota := fun (_ : Fin 2) => 1 / 2
  pay := fun (c : Fin 2) (_ : Fin 2) => (c.val : ℝ)
  beta := 1 / 2
  contingent := witnessContingent
  constitutionOf := witnessConstitutionOf
  capitalNext := fun (s : Fin 2) (_ : Fin 2) => (s.val : ℝ) + 1

/-- The witness economic kernel is stochastic: uniform rows over
two shocks. -/
theorem witness_kernel_stochastic :
    StochasticEconomy.Stochastic witnessData.econKernel :=
  ⟨fun (_ : Fin 2) (_ : Fin 2) => by
      show (0 : ℝ) ≤ 1 / 2
      norm_num,
    fun (_ : Fin 2) => by
      show (∑ _s' : Fin 2, (1 : ℝ) / 2) = 1
      rw [Fin.sum_univ_two]
      norm_num⟩

/-- The witness satisfies the supplied compatibility interface,
derived from menu-shock coherence in the two compared fields by
`supportCompatibility_of_coherence`. The interface is therefore
dischargeable, not merely assumed, in at least one non-degenerate
economy. -/
theorem witness_support_compatibility :
    SupportCompatibility witnessData :=
  supportCompatibility_of_coherence (S := Fin 2) (G := Fin 2)
    (I := Fin 2) witnessData
    (fun (_ : Fin 2) (_ : Fin 2) => rfl)
    (fun (_ : Fin 2) (_ : Fin 2) => rfl)

/-- Every headline hypothesis holds at the witness, with explicit
numerical values: weights one half, quotas one half, discount
one half, payoff bound one, capital floor one and cap two. -/
theorem witness_hypotheses :
    (∀ (c : Fin 2) (i : Fin 2), 0 ≤ witnessData.weights c i) ∧
      (∀ (c : Fin 2), 1 / 2 ≤ witnessData.quota c) ∧
      0 ≤ witnessData.beta ∧ witnessData.beta < 1 ∧
      (∀ (c : Fin 2) (i : Fin 2), |witnessData.pay c i| ≤ 1) ∧
      (∀ (s : Fin 2) (c : Fin 2),
        1 ≤ witnessData.capitalNext s c) ∧
      ∀ (s : Fin 2) (c : Fin 2),
        witnessData.capitalNext s c ≤ 2 := by
  refine ⟨fun (_ : Fin 2) (_ : Fin 2) => by
      show (0 : ℝ) ≤ 1 / 2
      norm_num,
    fun (_ : Fin 2) => le_refl (1 / 2), by
      show (0 : ℝ) ≤ 1 / 2
      norm_num, by
      show (1 : ℝ) / 2 < 1
      norm_num,
    ?_, ?_, ?_⟩
  · intro c i
    have hlt : c.val < 2 := c.isLt
    have hval : c.val = 0 ∨ c.val = 1 := by omega
    show |(c.val : ℝ)| ≤ 1
    rcases hval with h | h <;> rw [h] <;> norm_num
  · intro s c
    show (1 : ℝ) ≤ (s.val : ℝ) + 1
    have hnn : (0 : ℝ) ≤ (s.val : ℝ) := Nat.cast_nonneg s.val
    linarith
  · intro s c
    have hlt : s.val < 2 := s.isLt
    have hval : s.val = 0 ∨ s.val = 1 := by omega
    show (s.val : ℝ) + 1 ≤ 2
    rcases hval with h | h <;> rw [h] <;> norm_num

/-- Non-vacuity: the headline applies at the witness economy and
produces an equilibrium adoption rule at which the joint kernel
is stochastic, compatibility holds, an invariant law exists, and
expected successor capital lies between one and two from every
current pair. -/
theorem witness_headline_applies :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        witnessData.weights witnessData.quota witnessData.prop
        witnessData.pay witnessData.beta,
      StochasticEconomy.Stochastic
          (jointKernel witnessData.econKernel witnessData.prop
            eq.p) ∧
        Compatible witnessData eq.p ∧
        (∃ μ : Fin 2 → ℝ, MarkovStationary.Law μ ∧
          InvariantLaws.Stationary
            (MarkovGovernance.kernelOf witnessData.prop eq.p) μ) ∧
        ∀ (s : Fin 2) (c : Fin 2),
          1 ≤ StochasticEconomy.expect
                (jointKernel witnessData.econKernel
                  witnessData.prop eq.p)
                (fun (y : Fin 2 × Fin 2) =>
                  witnessData.capitalNext y.1 y.2) (s, c) ∧
            StochasticEconomy.expect
                (jointKernel witnessData.econKernel
                  witnessData.prop eq.p)
                (fun (y : Fin 2 × Fin 2) =>
                  witnessData.capitalNext y.1 y.2) (s, c) ≤ 2 := by
  obtain ⟨hw, hq, hβ, hβ1, hB, hm, hM⟩ := witness_hypotheses
  obtain ⟨eq, hstoch, hcompat, hμ, hcap, _⟩ :=
    stochastic_governed_economy_exists (S := Fin 2) (G := Fin 2)
      (I := Fin 2) witnessData hw hq hβ hβ1 1 zero_le_one hB
      witness_kernel_stochastic witness_support_compatibility 1 2
      hm hM
  exact ⟨eq, hstoch, hcompat, hμ, hcap⟩

/-- The witness also carries an explicit pure equilibrium at the
status-quo agenda with adoption identically zero, cited from
Stage 1287, so the witness economy is not only an existence
instance: its adoption rule is exhibited. -/
theorem witness_explicit_equilibrium :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        witnessData.weights witnessData.quota id witnessData.pay
        witnessData.beta,
      ∀ (c : Fin 2), eq.p c = 0 := by
  obtain ⟨hw, -, hβ, hβ1, -, -, -⟩ := witness_hypotheses
  exact pure_status_quo_equilibrium (S := Fin 2) (G := Fin 2)
    (I := Fin 2) witnessData hw
    (fun (_ : Fin 2) => by
      show (0 : ℝ) ≤ 1 / 2
      norm_num) hβ hβ1

/-- Explicit joint transition weights at the witness under never
adopting: the shock moves uniformly while governance stays, so
the joint weight to a different shock at the same governance
state is one half and to the other governance state is zero.
This is the product construction computed, not merely asserted. -/
theorem witness_joint_weights :
    jointKernel witnessData.econKernel witnessData.prop
        (fun (_ : Fin 2) => 0) (0, 0) (1, 0) = 1 / 2 ∧
      jointKernel witnessData.econKernel witnessData.prop
        (fun (_ : Fin 2) => 0) (0, 0) (1, 1) = 0 ∧
      jointKernel witnessData.econKernel witnessData.prop
        (fun (_ : Fin 2) => 0) (0, 0) (0, 0) = 1 / 2 := by
  simp only [jointKernel, MarkovGovernance.kernelOf, witnessData]
  norm_num

/-- Explicit expected successor capital at the witness under
never adopting: successor capital is one plus the successor shock
index, the shock is uniform, and the expectation from any current
pair is three halves, strictly inside the floor and cap. The
capital leg of the headline is therefore non-degenerate at the
witness. -/
theorem witness_expected_capital :
    StochasticEconomy.expect
        (jointKernel witnessData.econKernel witnessData.prop
          (fun (_ : Fin 2) => 0))
        (fun (y : Fin 2 × Fin 2) =>
          witnessData.capitalNext y.1 y.2) (0, 0) = 3 / 2 := by
  have hfun : (fun (y : Fin 2 × Fin 2) =>
        witnessData.capitalNext y.1 y.2) =
      fun (y : Fin 2 × Fin 2) => (y.1.val : ℝ) + 1 :=
    funext fun (y : Fin 2 × Fin 2) => rfl
  rw [hfun, joint_expect_econ (S := Fin 2) (G := Fin 2)
    witnessData.econKernel witnessData.prop
    (fun (_ : Fin 2) => 0)
    (fun (_ : Fin 2) => ⟨le_refl 0, zero_le_one⟩)
    (fun (s : Fin 2) => (s.val : ℝ) + 1) 0 0]
  unfold StochasticEconomy.expect
  show (∑ s' : Fin 2, (1 : ℝ) / 2 * ((s'.val : ℝ) + 1)) = 3 / 2
  rw [Fin.sum_univ_two]
  norm_num

end StochasticGovernedEconomy
#print axioms StochasticGovernedEconomy.jointKernel
#print axioms StochasticGovernedEconomy.Data
#print axioms StochasticGovernedEconomy.SuccessorCompatible
#print axioms StochasticGovernedEconomy.Compatible
#print axioms StochasticGovernedEconomy.SupportCompatibility
#print axioms StochasticGovernedEconomy.govKernel_stochastic
#print axioms StochasticGovernedEconomy.jointKernel_nonneg
#print axioms StochasticGovernedEconomy.jointKernel_row_sum
#print axioms StochasticGovernedEconomy.jointKernel_stochastic
#print axioms StochasticGovernedEconomy.jointKernel_apply_of_neither
#print axioms StochasticGovernedEconomy.jointKernel_marginal_econ
#print axioms StochasticGovernedEconomy.jointKernel_marginal_gov
#print axioms StochasticGovernedEconomy.joint_expect_econ
#print axioms StochasticGovernedEconomy.joint_expect_gov
#print axioms StochasticGovernedEconomy.joint_expect_const
#print axioms StochasticGovernedEconomy.joint_expect_mono
#print axioms StochasticGovernedEconomy.joint_expect_le_of_le
#print axioms StochasticGovernedEconomy.joint_expect_ge_of_ge
#print axioms StochasticGovernedEconomy.supportCompatibility_of_coherence
#print axioms StochasticGovernedEconomy.pos_joint_imp_pos_marginals
#print axioms StochasticGovernedEconomy.dated_rule_nonanticipating
#print axioms StochasticGovernedEconomy.dated_rule_version_and_lam
#print axioms StochasticGovernedEconomy.emergency_sunset
#print axioms StochasticGovernedEconomy.beats_not_both_ways_joint
#print axioms StochasticGovernedEconomy.stationary_value_unique_joint
#print axioms StochasticGovernedEconomy.pure_status_quo_equilibrium
#print axioms StochasticGovernedEconomy.capital_expectation_between
#print axioms StochasticGovernedEconomy.stochastic_governed_economy_exists
#print axioms StochasticGovernedEconomy.negative_incompatible_successor_positive_prob
#print axioms StochasticGovernedEconomy.negative_no_universal_compatibility
#print axioms StochasticGovernedEconomy.negative_beta_one_no_value
#print axioms StochasticGovernedEconomy.negative_invariant_law_not_equilibrium
#print axioms StochasticGovernedEconomy.witnessConstitutionOf
#print axioms StochasticGovernedEconomy.witnessContingent
#print axioms StochasticGovernedEconomy.witnessData
#print axioms StochasticGovernedEconomy.witness_kernel_stochastic
#print axioms StochasticGovernedEconomy.witness_support_compatibility
#print axioms StochasticGovernedEconomy.witness_hypotheses
#print axioms StochasticGovernedEconomy.witness_headline_applies
#print axioms StochasticGovernedEconomy.witness_explicit_equilibrium
#print axioms StochasticGovernedEconomy.witness_joint_weights
#print axioms StochasticGovernedEconomy.witness_expected_capital
