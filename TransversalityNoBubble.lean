/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteToInfinite
import FiatNoBubble
import ForwardValuation
import HouseholdPlan
import EndogenousIncomeExpenditureSaving

/-!
# Transversality and no bubble (Stage 1272)

On a Stage 1271 infinite path, household transversality is
**derived** from bounded positions, not assumed — the contrast
is Stage 980/297's successors `RamseySufficient.optimal` and
`HouseholdPlan.optimal`, where transversality is a hypothesis.
The bounded-position input here is the invariant domain itself:
ownership shares lie in the simplex at every date (Stage 1254),
so holdings are bounded by one, the claim price is the constant
issuance price `par.ph`, and the discount factor decays
geometrically at each type's patience. The terminal term is
then at most `βi^t * par.ph`, the Stage 297 `term_bound` shape
instantiated on the equilibrium path.

**Regime stated exactly.** The stochastic discount factor is
`sdfOf par i t = (par.βi i)^t`: the marginal rate of
substitution along a stationary consumption path. A general
consumption path rescales it by the curvature term; that
rescaling is not proved here and is named, not hidden. Types
at the no-borrowing corner (`βi * R ≤ 1`, Stage 1183 wedge,
Stage 1249 marginal saving rate zero) satisfy the same
transversality bound — bounded holdings do not care why saving
is zero — but Euler *equality* is not claimed for them; the
pricing equation below is a named per-date regime condition
(equalisation or matching corner, Stage 1251 attainability),
not a theorem about every type.

* `holding_bounded`: simplex shares bound holdings in `[0, 1]`.
* `tvc_derived` (headline): every type satisfies
  `HouseholdTVC` on any Stage 1271 infinite equilibrium, and
  the Stage 1037 `FiatNoBubble.TVC` holds for the claim.
* `corner_and_interior_rates`: the Stage 1249 marginal saving
  rate is zero exactly at the corner `β * R ≤ 1` and lies in
  `(0, 1)` in the interior; transversality holds in both.
* `claim_price_fundamental`: under the named pricing regime
  and non-negative distributions, the claim price is the
  discounted dividend sum (`FiatNoBubble.fundamental`
  instantiated — the first connection of Stage 1037 to an
  equilibrium path); the bubble term is zero.
* `bubble_without_tvc` (NEGATIVE): without the bounded-position
  domain, a positive zero-dividend price path meets the Euler
  equation at every date and violates transversality
  (`FiatNoBubble.euler_path_not_tvc`,
  `ForwardValuation.bubble_solves`); with transversality the
  same claim is worth zero (`FiatNoBubble.no_bubble`,
  `fiat_zero` form). Positive fiat value needs a primitive
  service dividend, priced in `stationary_regression`.
* `tvc_sufficiency_joined`: Euler plus the derived
  transversality bound discharges the transversality hypothesis
  of `HouseholdPlan.optimal` in the bounded-asset,
  consumption-floored class, closing that hypothesis in this
  regime. General CRRA optimality is Milestone 6.
* `stationary_regression`: constant dividend `d` at discount
  `β` has claim price `β * d / (1 - β) = d / (R - 1)` at
  `R = 1 / β` (`FiatNoBubble.constant_service`).
* `transversality_witness`: non-vacuity. The Stage 1271
  witness infinite equilibrium satisfies every hypothesis and
  transversality holds there; numerically, patience `1/2` at
  return `3` is interior and patience `1/4` at return `3` is
  at the corner, with terminal terms `ph / 2^t` and
  `ph / 4^t` at dates `0, 1, 2` computed.

**Built on.** Stage 1271 (infinite equilibrium, witness),
Stage 1254 (domain simplex), Stage 1249 (marginal saving
rate), Stage 1183 (no-borrowing corner), Stage 1251
(attainability regime), Stage 1037 `FiatNoBubble` and Stage
1036 `ForwardValuation` (abstract engines, cited not
re-proved), Stage 297 (bounded-position transversality shape),
`HouseholdPlan.optimal` (sufficiency with transversality
assumed there, discharged here in regime).

**Status: PARTIAL.** Stationary-consumption discount factor,
constant issuance claim price, pricing equation as named
regime condition, bounded assets and consumption floor for
sufficiency. General consumption-path discounting, endogenous
claim-price formation away from `par.ph`, Euler equality at
the corner, and general CRRA optimality remain open. Draft,
not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.
Stage 1271 is a draft at writing time; if its landed interface
differs, this stage absorbs the difference and says so.

**Not claimed.** That the pricing regime holds at every date
of every equilibrium; price discovery; welfare optimality in
general; any number about a real economy.
-/

noncomputable section

namespace TransversalityNoBubble

open DynamicComputeEquilibriumState
open Filter Topology

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- Household stochastic discount factor along a stationary
consumption path: patience compounded. A non-stationary
consumption path rescales this by the curvature term; that
rescaling is named in the header, not proved here. -/
def sdfOf (par : ComputeEquilibriumParams I κ J) (i : I) :
    ℕ → ℝ :=
  fun t => (par.βi i) ^ t

#print axioms TransversalityNoBubble.sdfOf

/-- Ownership claim price: the constant issuance price. Price
formation away from `par.ph` is not claimed. -/
def claimPrice (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (_eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) : ℕ → ℝ :=
  fun _ => par.ph

#print axioms TransversalityNoBubble.claimPrice

/-- Per-unit dividend: the date's distribution. Shares sum to
one on the domain, so the distribution is the per-unit
dividend of the whole ownership claim. -/
def dividendOf (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) : ℕ → ℝ :=
  fun t => (eq.sel t).D

#print axioms TransversalityNoBubble.dividendOf

/-- Household transversality on the infinite path: discounted
terminal claim value of the type's holding vanishes. -/
def HouseholdTVC (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) : Prop :=
  Tendsto (fun t => sdfOf par i t * claimPrice par menu b eq t *
    (eq.state t).x i) atTop (𝓝 0)

#print axioms TransversalityNoBubble.HouseholdTVC

omit [DecidableEq J] [Nonempty I] in
/-- **Holdings are bounded by the domain.** Simplex shares at
every date bound each type's holding in `[0, 1]`; this is the
bounded-position input transversality is derived from. -/
theorem holding_bounded
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) (t : ℕ) :
    0 ≤ (eq.state t).x i ∧ (eq.state t).x i ≤ 1 := by
  have hsimplex := (eq.inDomain t).2.2.2.2.2.1
  refine ⟨hsimplex.1 i, ?_⟩
  calc (eq.state t).x i
      ≤ ∑ j, (eq.state t).x j :=
        Finset.single_le_sum (f := (eq.state t).x)
          (fun j _ => hsimplex.1 j) (Finset.mem_univ i)
    _ = 1 := hsimplex.2

#print axioms TransversalityNoBubble.holding_bounded

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: transversality derived.** On any Stage 1271
infinite equilibrium, every type satisfies `HouseholdTVC`,
with terminal term at most `(par.βi i)^t * par.ph`; and the
Stage 1037 transversality condition holds for the claim
itself. Nothing is assumed about saving behaviour: bounded
holdings from the domain and geometric discounting do the
work, at the corner as in the interior. -/
theorem tvc_derived
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) :
    (∀ i : I, HouseholdTVC par menu b eq i) ∧
    ∀ i : I, FiatNoBubble.TVC (sdfOf par i)
      (claimPrice par menu b eq) := by
  have hbound : ∀ (i : I) (t : ℕ),
      |sdfOf par i t * claimPrice par menu b eq t *
        (eq.state t).x i| ≤ (par.βi i) ^ t * par.ph := by
    intro i t
    have hhold := holding_bounded par menu b eq i t
    have hβ : 0 < par.βi i := V.hβi i
    unfold sdfOf claimPrice
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hβ t),
      abs_of_pos V.hph, abs_of_nonneg hhold.1]
    calc (par.βi i) ^ t * par.ph * (eq.state t).x i
        ≤ (par.βi i) ^ t * par.ph * 1 :=
          mul_le_mul_of_nonneg_left hhold.2
            (mul_nonneg (pow_nonneg hβ.le t) V.hph.le)
      _ = (par.βi i) ^ t * par.ph := mul_one _
  have hgeom : ∀ i : I,
      Tendsto (fun t => (par.βi i) ^ t * par.ph) atTop (𝓝 0) :=
    fun i => by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (V.hβi i).le
          (V.hβi1 i)).mul_const par.ph
  refine ⟨fun i => squeeze_zero_norm (fun t => ?_) (hgeom i),
    fun i => ?_⟩
  · rw [Real.norm_eq_abs]
    exact hbound i t
  · unfold FiatNoBubble.TVC sdfOf claimPrice
    simpa using hgeom i

#print axioms TransversalityNoBubble.tvc_derived

/-- **Corner and interior, priced.** The Stage 1249 marginal
saving rate is zero exactly at the no-borrowing corner
`β * R ≤ 1` and lies in `(0, 1)` in the interior `1 < β * R`
(at positive return). Transversality above needs neither:
Euler equality is the interior statement, and is not claimed
at the corner. -/
theorem corner_and_interior_rates {β R : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hR : 0 < R) :
    (EndogenousIncomeExpenditureSaving.marginalSavingRate β R
        = 0 ↔ β * R ≤ 1) ∧
    (1 < β * R →
      0 < EndogenousIncomeExpenditureSaving.marginalSavingRate
          β R ∧
      EndogenousIncomeExpenditureSaving.marginalSavingRate β R
        < 1) := by
  unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
  have hden : 0 < R * (1 + β) := mul_pos hR (by linarith)
  constructor
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      have hpos : 0 < (β * R - 1) / (R * (1 + β)) :=
        div_pos (by linarith) hden
      rw [max_eq_right hpos.le] at h
      exact hpos.ne' h
    · intro h
      have hnonpos : (β * R - 1) / (R * (1 + β)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      exact max_eq_left hnonpos
  · intro h
    have hpos : 0 < (β * R - 1) / (R * (1 + β)) :=
      div_pos (by linarith) hden
    rw [max_eq_right hpos.le]
    refine ⟨hpos, ?_⟩
    rw [div_lt_one hden]
    nlinarith [mul_pos hβ hR]

#print axioms TransversalityNoBubble.corner_and_interior_rates

omit [DecidableEq J] [Nonempty I] in
/-- **Claim price equals fundamental value.** Under the named
pricing regime — the per-date Euler/portfolio equation
`FiatNoBubble.Prices` for the type's discount factor, the
Stage 1251 equalisation-or-matching-corner condition in
pricing form — and non-negative distributions, the discounted
claim price is the sum of discounted dividends. The bubble
term is zero; this is Stage 1037 `fundamental` instantiated
on the equilibrium path, with transversality supplied by
`tvc_derived` rather than assumed. -/
theorem claim_price_fundamental
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I)
    (hprice : FiatNoBubble.Prices (sdfOf par i)
      (claimPrice par menu b eq) (dividendOf par menu b eq))
    (hdiv : ∀ t, 0 ≤ dividendOf par menu b eq t) (t : ℕ) :
    HasSum (fun k => sdfOf par i (t + k + 1) *
        dividendOf par menu b eq (t + k + 1))
      (sdfOf par i t * claimPrice par menu b eq t) :=
  FiatNoBubble.fundamental
    (fun s => pow_pos (V.hβi i) s) hdiv hprice
    ((tvc_derived par V menu b eq).2 i) t

#print axioms TransversalityNoBubble.claim_price_fundamental

/-- **NEGATIVE: without bounded positions, the bubble
clears.** Dropping the domain, a positive zero-dividend price
path `p0 * β⁻¹^t` meets the Euler equation at every date and
violates transversality; a bubble term added to any solution
of the Stage 1036 recursion still solves it. With
transversality imposed, the same zero-dividend claim is worth
zero at every date. Bounded holdings are therefore not a
technicality: they are what excludes the bubble. -/
theorem bubble_without_tvc {β p0 : ℝ} (hβ0 : 0 < β)
    (_hβ1 : β < 1) (hp0 : 0 < p0) :
    FiatNoBubble.Prices (fun t => β ^ t)
        (fun t => p0 * β⁻¹ ^ t) (fun _ => 0) ∧
    ¬ FiatNoBubble.TVC (fun t => β ^ t)
        (fun t => p0 * β⁻¹ ^ t) ∧
    (∀ (d v : ℕ → ℝ), ForwardValuation.Solves β d v →
      ForwardValuation.Solves β d
        (fun t => v t + p0 * β⁻¹ ^ t)) ∧
    (∀ p : ℕ → ℝ, FiatNoBubble.Prices (fun t => β ^ t) p
        (fun _ => 0) → FiatNoBubble.TVC (fun t => β ^ t) p →
      ∀ t, p t = 0) := by
  refine ⟨FiatNoBubble.euler_path hβ0, ?_,
    fun d v hv => ForwardValuation.bubble_solves hβ0 hv p0,
    fun p hp hT t => FiatNoBubble.no_bubble
      (fun s => pow_pos hβ0 s) hp hT t⟩
  exact (FiatNoBubble.euler_path_not_tvc hβ0
    (FiatNoBubble.euler_path hβ0)).2 (by simpa using hp0)

#print axioms TransversalityNoBubble.bubble_without_tvc

/-- **Sufficiency joined.** The transversality hypothesis of
`HouseholdPlan.optimal` is discharged from bounded assets and
a consumption floor: the terminal term is at most
`β^T * B / cmin`, geometric. Euler plus derived
transversality therefore gives optimality among feasible
infinite plans in this class, with every other hypothesis of
the cited theorem carried explicitly. -/
theorem tvc_sufficiency_joined (β φ : ℝ)
    (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ : 0 ≤ φ) (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t)
    (ha : ∀ t, 0 ≤ a t)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1)
    (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < HouseholdPlan.cons R w ℓ a t)
    (hc' : ∀ t, 0 < HouseholdPlan.cons R w ℓ' a' t)
    (hin : ∀ t, HouseholdPlan.Intra (w t) φ
      (HouseholdPlan.cons R w ℓ a t) (ℓ t))
    (heu : ∀ t, β * R (t + 1) *
        HouseholdPlan.cons R w ℓ a t ≤
      HouseholdPlan.cons R w ℓ a (t + 1))
    (hslack : ∀ t, 0 < a (t + 1) →
      HouseholdPlan.cons R w ℓ a (t + 1) =
        β * R (t + 1) * HouseholdPlan.cons R w ℓ a t)
    {B cmin : ℝ} (hB : ∀ t, a t ≤ B) (hB0 : 0 ≤ B)
    (hcmin : ∀ t, cmin ≤ HouseholdPlan.cons R w ℓ a t)
    (hcmin0 : 0 < cmin) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ Finset.range n,
        β ^ t * HouseholdPlan.period φ R w ℓ a t)
      atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ Finset.range n,
        β ^ t * HouseholdPlan.period φ R w ℓ' a' t)
      atTop (𝓝 U')) :
    U' ≤ U := by
  have htvc : Tendsto
      (fun T : ℕ => β ^ T * a (T + 1) /
        HouseholdPlan.cons R w ℓ a T) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun T : ℕ => β ^ T * (B / cmin))
        atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le
          hβ1).mul_const (B / cmin)
    refine squeeze_zero_norm (fun T => ?_) hgeom
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (mul_nonneg (pow_nonneg hβ.le T) (ha _)),
      abs_of_pos (hc T)]
    rw [div_le_iff₀ (hc T)]
    calc β ^ T * a (T + 1)
        ≤ β ^ T * B :=
          mul_le_mul_of_nonneg_left (hB _)
            (pow_nonneg hβ.le T)
      _ = β ^ T * (B / cmin) * cmin := by
          rw [mul_assoc, div_mul_cancel₀ _ hcmin0.ne']
      _ ≤ β ^ T * (B / cmin) *
            HouseholdPlan.cons R w ℓ a T :=
          mul_le_mul_of_nonneg_left (hcmin T)
            (mul_nonneg (pow_nonneg hβ.le T)
              (div_nonneg hB0 hcmin0.le))
  exact HouseholdPlan.optimal β φ R w ℓ a ℓ' a' hβ hφ h0 ha'
    ha hℓ hℓ' hc hc' hin heu hslack htvc U U' hU hU'

#print axioms TransversalityNoBubble.tvc_sufficiency_joined

/-- **Stationary regression.** A constant dividend `d` at
discount `β` has claim price `β * d / (1 - β)` under pricing
plus transversality, which is `d / (R - 1)` at gross return
`R = 1 / β`; positive exactly when the dividend is. A
zero-dividend claim is the `d = 0` case: price zero, the
fiat boundary of `bubble_without_tvc`. -/
theorem stationary_regression {β d : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (p : ℕ → ℝ) :
    (FiatNoBubble.Prices (fun t => β ^ t) p (fun _ => d) ∧
      FiatNoBubble.TVC (fun t => β ^ t) p) ↔
    p = (fun _ => β * d / (1 - β)) ∧
    β * d / (1 - β) = d / (β⁻¹ - 1) := by
  have hform : β * d / (1 - β) = d / (β⁻¹ - 1) := by
    have hβ' : β ≠ 0 := hβ0.ne'
    have h1β : (1 : ℝ) - β ≠ 0 := (sub_pos.mpr hβ1).ne'
    field_simp
  constructor
  · intro h
    exact ⟨(FiatNoBubble.constant_service hβ0 hβ1 p).1 h,
      hform⟩
  · rintro ⟨h, -⟩
    exact (FiatNoBubble.constant_service hβ0 hβ1 p).2 h

#print axioms TransversalityNoBubble.stationary_regression

/-- **Non-vacuity witness.** The Stage 1271 witness infinite
equilibrium satisfies every hypothesis of `tvc_derived`, and
transversality holds there. Numerically the two regimes of
`corner_and_interior_rates` both occur: patience `1/2` at
return `3` is interior with rate `1/9`, patience `1/4` at
return `3` is at the corner with rate `0`, and the terminal
bounds at dates `0, 1, 2` are `ph, ph/2, ph/4` and
`ph, ph/4, ph/16` respectively. -/
theorem transversality_witness :
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
        par menu b),
      (∀ i, HouseholdTVC par menu b eq i) ∧
      ∀ i, FiatNoBubble.TVC (sdfOf par i)
        (claimPrice par menu b eq)) ∧
    EndogenousIncomeExpenditureSaving.marginalSavingRate
        (1 / 2) 3 = 1 / 9 ∧
    EndogenousIncomeExpenditureSaving.marginalSavingRate
        (1 / 4) 3 = 0 ∧
    ∀ ph : ℝ, (1 / 2 : ℝ) ^ 0 * ph = ph ∧
      (1 / 2 : ℝ) ^ 1 * ph = ph / 2 ∧
      (1 / 2 : ℝ) ^ 2 * ph = ph / 4 ∧
      (1 / 4 : ℝ) ^ 0 * ph = ph ∧
      (1 / 4 : ℝ) ^ 1 * ph = ph / 4 ∧
      (1 / 4 : ℝ) ^ 2 * ph = ph / 16 := by
  obtain ⟨par, V, menu, b, -, -, -, -, -, -, -,
    ⟨inf, -, -⟩, -, -⟩ :=
    FiniteToInfinite.finite_to_infinite_witness
  refine ⟨⟨par, V, menu, b, inf,
      tvc_derived par V menu b inf⟩, ?_, ?_, fun ph => ?_⟩
  · unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
    rw [max_eq_right (by norm_num :
      (0 : ℝ) ≤ (1 / 2 * 3 - 1) / (3 * (1 + 1 / 2)))]
    norm_num
  · unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
    rw [max_eq_left (by norm_num :
      ((1 / 4 * 3 - 1) / (3 * (1 + 1 / 4)) : ℝ) ≤ 0)]
  · exact ⟨by ring, by ring, by ring, by ring, by ring,
      by ring⟩

#print axioms TransversalityNoBubble.transversality_witness

end TransversalityNoBubble

end
