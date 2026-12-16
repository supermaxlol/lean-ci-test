/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ShockIncidence
import SolvencyByConstruction
import RiskTransfer
import ComputeTechnologyMarkovShocks
import StochasticComputeDispatch
import StochasticComputeSolvency
import StochasticWorkerOwnerGEPartialDepreciation
import ComputeIncomeRiskSharing
import ComputeReserveOptimization
import ComputeCapacityRationing

/-!
# Compute loss incidence (Stage 1201)

Wave 5 put the reproducing economy under finite-state shocks and Wave 6
built the instruments that allocate the resulting risk: state-contingent
claims (Stage 1197), a voluntary risk pool (Stage 1198), reserves
(Stage 1199), incomplete claim markets (Stage 1200). This stage does the
accounting those instruments must all satisfy: who bears a compute-economy
loss, instrument by instrument, state by state. The bearer classes are
equity owners, fixed claimants, workers (wage channel), pool members,
the reserve (past contributors), and users (rationing channel). The
headline is an exhaustion identity, not an elimination result: in every
state the bearer losses sum to the statewise loss `L s`. Financing
structures differ in assignment, concentration, timing and side-effects
(default, rationing, exhaustion dates); none reduces the total.

`Incidence S κ` is loss borne by bearer class `κ` in state `S`;
`Exhausts L inc` is the statewise identity `∑ k, inc k s = L s`, stated
statewise, not in expectation — expected incidence then sums to expected
loss as a corollary, for every supplied law. Two incidence forms recur:
`equityIncidence w L`, loss split in proportion to ownership shares `w`,
and `cappedIncidence cap L`, a first bearer absorbing loss up to a cap
and a second bearer taking the excess. The capped form is both the
fixed-claim structure (owners' equity cushion first, claimants' shortfall
beyond) and the reserve structure (past contributors first, current
owners/users beyond exhaustion): the accounting is identical, the bearer
identity and timing are not, and the stage keeps that distinction explicit
rather than identifying the two structures.

**Supplied:** the loss process `L`, shares/claims/caps, the financing
structure, laws where expectations appear. **Derived:** the exhaustion
identities, concentration and channel quantification, and the two
NEGATIVE boundaries.

* `incidence_exhausts`: any incidence exhausting `L` statewise has
  expected bearer incidence summing to expected loss under every law,
  bearer by bearer and in total. Each structure below proves its own
  `Exhausts` leg; this is the common accounting they feed.
* `equity_incidence_proportional`: pure ownership splits loss in
  proportion to shares and exhausts it (Stage `shares_exhaust`); no
  bearer defaults against the loss itself (`own_shortfall_zero`), a
  positive share of a positive loss is positive (`share_solvent`), and
  the incidence ratio across states is the loss ratio, independent of
  the share (`share_ratio`) — proportional incidence is state-independent
  in ratio, which is exactly why it does not insure.
* `obsolescence_incidence`: the Stage 1188 obsolescence capital loss is
  borne by owners in proportion to shares, exhausting the per-unit loss
  statewise, nonnegatively, strictly when the cost gap is strict
  (`obsolescence_loss_statewise`).
* `fixed_claim_incidence_concentrated`: with fixed claim `D`, equity
  cushion `E` and revenue `R s`, loss against capital `D + E` is borne
  first by owners up to `E`; claimants bear exactly
  `ShockIncidence.shortfall D (R s)` beyond, positive exactly in the
  default states `defaults D R` (`shortfall_pos_iff`, `default_iff`).
  Leverage amplifies owner dispersion (`leverage_amplifies`), and the
  equity-versus-fixed comparison flips sign across the threshold
  `D / α` (`RiskTransfer.low_states`, `high_states`): incidence is
  concentrated, not shared.
* `wage_channel_incidence`: workers bear loss through the wage state even
  with zero ownership (Stage 1193
  `ownership_does_not_insure_wage_risk`, cited in full); a state-contingent
  payout `p s` (Stage 1197 claim or Stage 1198 pool payout) removes
  wage-channel incidence one-for-one, and removes it completely in state
  `s` exactly when `p s` equals the wage loss there. Nothing else in the
  ownership structure touches this channel.
* `rationing_incidence`: unserved demand is loss borne by users in
  shortfall states (Stage 1191 `shortfall_states`: unserved
  `max (M s - capTot cap s) 0`); class rationing reallocates that
  incidence across user classes with the total conserved
  (`shortfall_conservation`), so two admissible allocations have equal
  total user incidence and differ only in assignment — priority
  rationing (Stage 1159) chooses who bears it, not how much there is.
* `reserve_incidence_intertemporal`: a reserve `R` assigns today's loss
  first to past contributors, up to `R`; current bearers take
  `shortfallAt L R s` beyond. Statewise exhaustion holds, and in
  expectation paid plus shortfall is the mean loss (Stage 1199
  `paid_plus_shortfall`): sizing the reserve moves incidence between
  generations of bearers, it does not reduce the loss. On histories
  where net upkeep stays positive the reserve structure fails at a
  finite first date (Stage 1192 `failure_date_stochastic`), at which
  incidence jumps to current owners/users; the total is conserved
  throughout.
* `incidence_not_elimination` (NEGATIVE): no financing structure reduces
  statewise total incidence below `L s`; a claimed reduction forces some
  bearer bound to sum below the loss, contradicting exhaustion. Balanced
  transfers likewise reallocate aggregate income without removing its
  risk (Stage 1194 `aggregate_risk_unshareable`). "Risk transfer" that
  claims elimination is an accounting error, exhibited.
* `equal_expected_incidence_not_equal_risk` (NEGATIVE): two incidence
  profiles with equal expected incidence for a bearer — flat loss `1`
  in both states versus spread loss `0`/`2` — are ranked strictly by
  every strictly concave utility, flat above spread. Mean incidence is
  not incidence; the statewise profile is the object.

**Built on.** `ShockIncidence` (`shortfall`, `defaults`,
`own_shortfall_zero`, `shortfall_pos_iff`), `SolvencyByConstruction`
(`share_solvent`, `shares_exhaust`, `default_iff`, `leverage_amplifies`,
`share_ratio`), `RiskTransfer` (`low_states`, `high_states`), Stage 1188
(`obsolescence_loss_statewise`), Stage 1191 (`shortfall_states`), Stage
1192 (`failure_date_stochastic`), Stage 1193
(`ownership_does_not_insure_wage_risk`), Stage 1194
(`aggregate_risk_unshareable`), Stage 1199 (`paid_plus_shortfall`,
`shortfallAt`), Stage 1159 (`shortfall_conservation`). Stage 1198's pool
is not yet in the library, so pool payouts enter `wage_channel_incidence`
as an abstract state-contingent payout `p`; the pool's funding and
participation conditions are Stage 1198's, not restated here.

**Status: PARTIAL.** Statewise incidence accounting and the concave
ranking are proved for the stated structures, but there is no equilibrium
incidence response: prices from Stage 1200 feeding back into who chooses
which structure, and quantities adjusting to the assignment, are named
open. Bearer classes are supplied, not derived from an ownership
register; the wage-channel payout is abstract pending Stage 1198.

**Not claimed.** That any structure is welfare-superior in general, that
reserves or pools insure aggregate risk, or any number about a real
economy.
-/

namespace ComputeLossIncidence

open scoped BigOperators
open Finset

/-- Loss borne by bearer class `κ` in state `S`. -/
def Incidence (S κ : Type*) := κ → S → ℝ

/-- Statewise exhaustion: bearer losses sum to the statewise loss in
every state, not merely in expectation. -/
def Exhausts {S κ : Type*} [Fintype κ] (L : S → ℝ)
    (inc : Incidence S κ) : Prop :=
  ∀ s, ∑ k, inc k s = L s

/-- Pure-ownership incidence: loss split in proportion to shares `w`. -/
def equityIncidence {S κ : Type*} (w : κ → ℝ) (L : S → ℝ) :
    Incidence S κ :=
  fun k s => w k * L s

/-- Capped incidence: bearer `0` absorbs loss up to `cap`, bearer `1`
takes the excess. Read as owners-then-claimants with `cap` the equity
cushion, or reserve-then-current-bearers with `cap` the reserve. -/
def cappedIncidence {S : Type*} (cap : ℝ) (L : S → ℝ) :
    Incidence S (Fin 2) :=
  fun k s => if k = 0 then min (L s) cap else max (L s - cap) 0

private theorem capped_sum {S : Type*} (cap : ℝ) (L : S → ℝ) (s : S) :
    min (L s) cap + max (L s - cap) 0 = L s := by
  rcases le_total (L s) cap with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : L s - cap ≤ 0)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ L s - cap)]
    ring

private theorem capped_exhausts {S : Type*} (cap : ℝ) (L : S → ℝ) :
    Exhausts L (cappedIncidence cap L) := by
  intro s
  rw [Fin.sum_univ_two]
  unfold cappedIncidence
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  exact capped_sum cap L s

/-- **Incidence exhausts the loss, statewise and in expectation.** Any
incidence structure exhausting `L` in every state has expected bearer
incidence summing to expected loss under every supplied law `π`, in
total and bearer by bearer. The structures below each prove their own
statewise leg; this is the accounting identity they all feed. -/
theorem incidence_exhausts {S κ : Type*} [Fintype S] [Fintype κ]
    (L : S → ℝ) (inc : Incidence S κ) (h : Exhausts L inc)
    (π : S → ℝ) :
    (∀ s, ∑ k, inc k s = L s) ∧
    (∑ s, π s * ∑ k, inc k s = ∑ s, π s * L s) ∧
    (∑ k, ∑ s, π s * inc k s = ∑ s, π s * L s) := by
  refine ⟨h, Finset.sum_congr rfl fun s _ => by rw [h s], ?_⟩
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← Finset.mul_sum, h s]

/-- **Pure ownership: proportional incidence, no default state.** Loss
is split in proportion to shares and exhausted
(`SolvencyByConstruction.shares_exhaust`); no bearer's share of the loss
exceeds the loss, so the shortfall against it is zero
(`ShockIncidence.own_shortfall_zero`); a positive share of a positive
loss is a positive incidence (`share_solvent`); and the incidence ratio
across states equals the loss ratio whatever the share (`share_ratio`)
— proportional incidence tracks the loss state by state, which is why
ownership alone does not insure. -/
theorem equity_incidence_proportional {S κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw1 : ∑ k, w k = 1) (hw0 : ∀ k, 0 ≤ w k)
    (L : S → ℝ) (hL : ∀ s, 0 < L s) :
    Exhausts L (equityIncidence w L) ∧
    (∀ k s, equityIncidence w L k s = w k * L s ∧
      0 ≤ equityIncidence w L k s) ∧
    (∀ k s, ShockIncidence.shortfall (w k * L s) (L s) = 0) ∧
    (∀ k s, 0 < w k → 0 < equityIncidence w L k s) ∧
    (∀ k s s', 0 < w k →
      equityIncidence w L k s / equityIncidence w L k s' = L s / L s') := by
  have hwle : ∀ k, w k ≤ 1 := by
    intro k
    have hsingle : w k ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ k)
    linarith
  refine ⟨fun s => SolvencyByConstruction.shares_exhaust L w hw1 s,
    fun k s => ⟨rfl, mul_nonneg (hw0 k) (hL s).le⟩,
    fun k s => ShockIncidence.own_shortfall_zero (α := w k) (r := L s)
      (hwle k) (hL s).le,
    fun k s hk => SolvencyByConstruction.share_solvent L (w k) hL hk s,
    fun k s s' hk => SolvencyByConstruction.share_ratio (L s) (L s')
      (w k) hk (hL s')⟩

/-- **Obsolescence incidence is proportional.** The Stage 1188 per-unit
capital loss `q - V u δh ρ (c s)` is borne by owners in proportion to
shares `α`, exhausting the loss in that state, nonnegatively, and
strictly positively when the new unit cost is strictly below the
pre-shock price (`obsolescence_loss_statewise`). -/
theorem obsolescence_incidence {S H : Type*} [Fintype S] [Fintype H]
    (tech : ComputeTechnologyMarkovShocks.TechShock S) (c : S → ℝ)
    (q u δh ρ : ℝ) (hr : 0 < δh + ρ)
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (s : S)
    (hc : c s ≤ u + q * (δh + ρ)) :
    (∑ i, equityIncidence α
        (fun s' => q - HardwareObsolescenceShocks.V u δh ρ (c s')) i s
      = q - HardwareObsolescenceShocks.V u δh ρ (c s)) ∧
    (∀ i, 0 ≤ equityIncidence α
        (fun s' => q - HardwareObsolescenceShocks.V u δh ρ (c s')) i s) ∧
    (c s < u + q * (δh + ρ) →
      0 < q - HardwareObsolescenceShocks.V u δh ρ (c s)) := by
  have h := ComputeTechnologyMarkovShocks.obsolescence_loss_statewise
    tech c q u δh ρ hr α hα hsum s hc
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Fixed claims concentrate incidence.** Against capital `D + E`
(fixed claim `D`, equity cushion `E ≥ 0`) and revenue `R s`, owners
bear the loss `max ((D + E) - R s) 0` first, up to `E`; claimants bear
exactly `ShockIncidence.shortfall D (R s)` beyond, positive exactly in
the default states `defaults D R`, equivalently where the owners'
residual `R s - D` is negative (`default_iff`). Total incidence still
exhausts the loss. Leverage amplifies the owners' dispersion
(`leverage_amplifies`), and against an equity share `α` of revenue the
fixed claimant does better in low states and worse in high states,
flipping at `D / α` (`RiskTransfer.low_states`, `high_states`):
concentration, not sharing. -/
theorem fixed_claim_incidence_concentrated {S : Type*} [Fintype S]
    (D E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    Exhausts (fun s => max ((D + E) - R s) 0)
        (cappedIncidence E (fun s => max ((D + E) - R s) 0)) ∧
    (∀ s, cappedIncidence E (fun s => max ((D + E) - R s) 0) 1 s
      = ShockIncidence.shortfall D (R s)) ∧
    (∀ s, 0 < cappedIncidence E (fun s => max ((D + E) - R s) 0) 1 s
      ↔ s ∈ ShockIncidence.defaults D R) ∧
    (∀ s, cappedIncidence E (fun s => max ((D + E) - R s) 0) 0 s ≤ E) ∧
    (∀ y y' b : ℝ, 0 < b → b < y' → y' < y →
      y / y' < (y - b) / (y' - b)) ∧
    (∀ α r : ℝ, 0 < α → α ≤ 1 → 0 ≤ r → r ≤ D / α →
      α * r ≤ min D r) ∧
    (∀ α r : ℝ, 0 < α → D / α ≤ r → min D r ≤ α * r) := by
  have hclaim : ∀ s, cappedIncidence E
        (fun s => max ((D + E) - R s) 0) 1 s
      = ShockIncidence.shortfall D (R s) := by
    intro s
    simp only [cappedIncidence]
    rw [ite_eq_right (by decide)]
    unfold ShockIncidence.shortfall
    rcases le_total (R s) D with h | h
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (D + E) - R s),
        max_eq_left (by linarith : (0 : ℝ) ≤ D + E - R s - E),
        max_eq_left (by linarith : (0 : ℝ) ≤ D - R s)]
      ring
    · rcases le_total (R s) (D + E) with h2 | h2
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (D + E) - R s),
          max_eq_right (by linarith : D + E - R s - E ≤ 0),
          max_eq_right (by linarith : D - R s ≤ 0)]
      · rw [max_eq_right (by linarith : (D + E) - R s ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) - E ≤ 0),
          max_eq_right (by linarith : D - R s ≤ 0)]
  refine ⟨capped_exhausts E _, hclaim, fun s => ?_, fun s => ?_,
    fun y y' b hb hy' hy =>
      SolvencyByConstruction.leverage_amplifies y y' b hb hy' hy,
    fun α r hα hα1 hr ht =>
      RiskTransfer.low_states (α := α) (D := D) (r := r) hα hα1 hr ht,
    fun α r hα ht =>
      RiskTransfer.high_states (α := α) (D := D) (r := r) hα ht⟩
  · rw [hclaim s, ShockIncidence.shortfall_pos_iff]
    simp [ShockIncidence.defaults]
  · unfold cappedIncidence
    rw [ite_eq_left rfl]
    exact min_le_right _ _

/-- **Wage-channel incidence.** A worker with labour and no capital
bears the wage state in consumption: two histories differing only in
the shock at `t` give different consumption, and below the accumulation
threshold consumption moves one-for-one with the wage (Stage 1193
`ownership_does_not_insure_wage_risk`, cited in full). Against a wage
loss `W s`, a state-contingent payout `p s` — a Stage 1197 contingent
claim or a Stage 1198 pool payout, entered abstractly — removes
incidence one-for-one: residual incidence `W s - p s` is nonnegative
when the payout does not exceed the loss, and vanishes in state `s`
exactly when the payout equals the loss there. Zero ownership share
means zero equity incidence and undiminished wage incidence. -/
theorem wage_channel_incidence {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    (hα : 0 < E.α) (hα1 : E.α < 1) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h h' : ℕ → S) {i : ι} (hi : E.H.k0 i = 0) (hℓ : 0 < E.H.ℓ i)
    (t : ℕ) (hagree : ∀ j < t, h j = h' j)
    (hdiff : E.tech.A (h t) ≠ E.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : E.β * w < (1 - E.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u)
    (W p : S → ℝ) (hp : ∀ s, p s ≤ W s) :
    ((StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h E.H i t
      ≠ StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h' E.H i t) ∧
    (w - (1 - E.β) * (w + Hh) < 0 ∧
      (1 - E.β) * (w + Hh) - w = (1 - E.β) * Hh - E.β * w ∧
      0 < (1 - E.β) * Hh - E.β * w ∧
      cc s ≠ cc u)) ∧
    (∀ s, 0 ≤ W s - p s) ∧
    (∀ s, W s - p s = 0 ↔ p s = W s) ∧
    (∀ s, equityIncidence (fun _ : ι => (0 : ℝ)) W i s = 0) := by
  refine ⟨StochasticWorkerOwnerGEPartialDepreciation.ownership_does_not_insure_wage_risk
      E hα hα1 hβ hK0 h h' hi hℓ t hagree hdiff hbelow hhtm hmove,
    fun s => by linarith [hp s],
    fun s => by constructor <;> intro hs <;> linarith,
    fun s => by simp [equityIncidence]⟩

/-- **Rationing incidence is borne by users, total conserved.** Under
state-contingent dispatch (Stage 1191), unserved demand in state `s`
is `max (M s - capTot cap s) 0` — loss borne by users in shortfall
states, with expected shortfall `shortfallMass` positive exactly when
some positive-mass state has demand above capacity. Across user
classes, rationing reallocates incidence with the total conserved
(Stage 1159 `shortfall_conservation`): any two admissible allocations
of the same capacity have equal total user incidence
`max (cumDemand d n - C) 0`, differing only in assignment. Priority
chooses who bears the loss, not how much loss there is. -/
theorem rationing_incidence {J S ι : Type*} [Fintype J] [Fintype S]
    [Fintype ι] [DecidableEq J] [Nonempty ι]
    {c cap : J → S → ℝ} {M : S → ℝ} {x : J → S → ℝ} {thr μ : S → ℝ}
    (hx : StochasticComputeDispatch.dispatchS c cap M x thr)
    (hμ : ∀ s, 0 ≤ μ s)
    {n : ℕ} {d y y' : ℕ → ℝ} {C : ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ d i)
    (hy' : ∀ i, 0 ≤ y' i ∧ y' i ≤ d i)
    (htot : ∑ i ∈ Finset.range n, y i ≤ C)
    (htot' : ∑ i ∈ Finset.range n, y' i ≤ C)
    (hwork : ∑ i ∈ Finset.range n, y i < C → ∀ i, i < n → y i = d i)
    (hwork' : ∑ i ∈ Finset.range n, y' i < C → ∀ i, i < n → y' i = d i) :
    (∀ s, M s - ∑ j, x j s
      = max (M s - StochasticComputeDispatch.capTot cap s) 0) ∧
    (0 < StochasticComputeDispatch.shortfallMass μ
        (StochasticComputeDispatch.capTot cap) M ↔
      ∃ s, 0 < μ s ∧ StochasticComputeDispatch.capTot cap s < M s) ∧
    (∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y i
      = max (ComputeCapacityRationing.cumDemand d n - C) 0) ∧
    (∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y i
      = ∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y' i) := by
  have h1191 := StochasticComputeDispatch.shortfall_states
    (c := c) (cap := cap) (M := M) (x := x) (lam := thr) (μ := μ) hx hμ
  have hcons := (ComputeCapacityRationing.shortfall_conservation
    (n := n) (d := d) (y := y) (C := C) hd hy htot hwork).1
  have hcons' := (ComputeCapacityRationing.shortfall_conservation
    (n := n) (d := d) (y := y') (C := C) hd hy' htot' hwork').1
  exact ⟨fun s => (h1191.1 s).2, h1191.2.2.1, hcons, by rw [hcons, hcons']⟩

/-- **Reserve incidence is intertemporal.** A reserve `R` assigns
today's loss first to past contributors, up to `R`; current bearers
take the excess `shortfallAt L R s`, strictly positive exactly when
the loss exceeds the reserve. Incidence exhausts the loss statewise,
and in expectation paid plus shortfall is the mean loss (Stage 1199
`paid_plus_shortfall`): reserve sizing moves incidence between past
and current bearers without reducing it. On histories where net
upkeep stays above a positive floor, the structure fails at a finite
first date (Stage 1192 `failure_date_stochastic`) — the date incidence
jumps, in full, to current owners/users. The accounting form is the
capped form of the fixed-claim structure; the bearers and timing
differ. -/
theorem reserve_incidence_intertemporal {S : Type*} [Fintype S]
    (μ L : S → ℝ) (R : ℝ)
    {b : (ℕ → S) → ComputeFirmBudgetPath.Budget}
    {Kc I δw δr δo : (ℕ → S) → ℕ → ℝ}
    {Clearing : (ℕ → S) → ℕ → Prop} {q B s0 : ℝ} (hs0 : 0 < s0)
    (hKc : ∀ h t, Kc h (t + 1)
      = (1 - (δw h t + δr h t + δo h t)) * Kc h t + I h t)
    (hcapex : ∀ h t, (b h).capex t = q * I h t) (hq : 0 ≤ q)
    (hfin : ∀ h t, (b h).financeIn t = 0 ∧ (b h).distributions t = 0)
    (hupkeep : ∀ h t, s0 ≤ ComputeProjectViabilityPath.netUpkeep (b h)
      (Kc h) (δw h) (δr h) (δo h) q t) :
    Exhausts L (cappedIncidence R L) ∧
    (∀ s, cappedIncidence R L 0 s = min (L s) R ∧
      cappedIncidence R L 1 s
        = ComputeReserveOptimization.shortfallAt L R s) ∧
    (∀ s, 0 < cappedIncidence R L 1 s ↔ R < L s) ∧
    ((∑ s, μ s * min (L s) R)
      + (∑ s, μ s * ComputeReserveOptimization.shortfallAt L R s)
      = LossReserve.mean μ L) ∧
    (∀ h, ∃ T t, t ≤ T ∧
      ((t < T ∧ ¬ Clearing h t) ∨ Kc h t < B ∨ (b h).cash t < 0 ∨
        (b h).cash t < (b h).reserve t) ∧
      (∀ u < t, ¬ ((u < T ∧ ¬ Clearing h u) ∨ Kc h u < B ∨
        (b h).cash u < 0 ∨ (b h).cash u < (b h).reserve u)) ∧
      (b h).cash0 + q * (Kc h 0 - B) < T * s0) := by
  refine ⟨capped_exhausts R L, fun s => ⟨?_, ?_⟩, fun s => ?_,
    (ComputeReserveOptimization.paid_plus_shortfall μ L R).1,
    StochasticComputeSolvency.failure_date_stochastic
      (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
      (Clearing := Clearing) (q := q) (B := B) (s := s0)
      hs0 hKc hcapex hq hfin hupkeep⟩
  · unfold cappedIncidence
    rw [ite_eq_left rfl]
  · simp only [cappedIncidence, ComputeReserveOptimization.shortfallAt]
    rw [ite_eq_right (by decide)]
  · simp only [cappedIncidence]
    rw [ite_eq_right (by decide)]
    constructor
    · intro hpos
      by_contra hle
      rw [max_eq_right (by linarith [le_of_not_gt hle] : L s - R ≤ 0)]
        at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ L s - R)]
      linarith

/-- **Incidence is not elimination (NEGATIVE).** No incidence
structure exhausting `L` has total incidence below `L s` in any state,
and bearer bounds summing below `L s` are incompatible with
exhaustion: a claimed elimination is an accounting error, exhibited.
Balanced transfers likewise reallocate aggregate income statewise
without removing its risk — if aggregate income is lower in one state,
some household consumes strictly less there (Stage 1194
`aggregate_risk_unshareable`). Structures differ in assignment and in
default/rationing side-effects, not in the total. -/
theorem incidence_not_elimination {S κ ι : Type*} [Fintype S]
    [Fintype κ] [Fintype ι]
    (L : S → ℝ) (inc : Incidence S κ) (h : Exhausts L inc)
    (y : ComputeIncomeRiskSharing.Income S ι)
    (τ : ComputeIncomeRiskSharing.Transfer S ι)
    (hτ : ComputeIncomeRiskSharing.Balanced τ) :
    (∀ s, ¬ ∑ k, inc k s < L s) ∧
    (∀ (a : κ → ℝ) (s : S), (∀ k, inc k s ≤ a k) →
      ∑ k, a k < L s → False) ∧
    (∀ s, ∑ i, (y i s + τ i s) = ∑ i, y i s) ∧
    (∀ s₁ s₂ : S, ∑ i, y i s₁ < ∑ i, y i s₂ →
      ∃ i, y i s₁ + τ i s₁ < y i s₂ + τ i s₂) := by
  have h1194 := ComputeIncomeRiskSharing.aggregate_risk_unshareable
    (S := S) (ι := ι) y τ hτ
  refine ⟨fun s hlt => by rw [h s] at hlt; exact lt_irrefl _ hlt,
    fun a s ha hsum => ?_, h1194.1, h1194.2⟩
  have hle : ∑ k, inc k s ≤ ∑ k, a k :=
    Finset.sum_le_sum fun k _ => ha k
  rw [h s] at hle
  linarith

/-- **Equal expected incidence is not equal risk (NEGATIVE).** A bearer
facing flat loss `1` in both of two equally likely states and a bearer
facing spread loss `0`/`2` have equal expected incidence, and different
statewise incidence; every strictly concave utility ranks the flat
profile strictly above the spread profile at any consumption level
`c`. Mean incidence is not incidence — the statewise profile, which
`Exhausts` keeps, is the object welfare comparisons see. -/
theorem equal_expected_incidence_not_equal_risk (c : ℝ) :
    ((1 : ℝ) + 1) / 2 = (0 + 2) / 2 ∧
    (∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
      (u (c - 0) + u (c - 2)) / 2 < u (c - 1)) := by
  refine ⟨by norm_num, fun u hu => ?_⟩
  simp only [sub_zero]
  have h := hu.2 (Set.mem_univ c) (Set.mem_univ (c - 2))
    (by intro hcon; linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  have hmid : (1 : ℝ) / 2 * c + 1 / 2 * (c - 2) = c - 1 := by ring
  rw [hmid] at h
  linarith

#print axioms ComputeLossIncidence.Incidence
#print axioms ComputeLossIncidence.Exhausts
#print axioms ComputeLossIncidence.equityIncidence
#print axioms ComputeLossIncidence.cappedIncidence
#print axioms ComputeLossIncidence.incidence_exhausts
#print axioms ComputeLossIncidence.equity_incidence_proportional
#print axioms ComputeLossIncidence.obsolescence_incidence
#print axioms ComputeLossIncidence.fixed_claim_incidence_concentrated
#print axioms ComputeLossIncidence.wage_channel_incidence
#print axioms ComputeLossIncidence.rationing_incidence
#print axioms ComputeLossIncidence.reserve_incidence_intertemporal
#print axioms ComputeLossIncidence.incidence_not_elimination
#print axioms ComputeLossIncidence.equal_expected_incidence_not_equal_risk

end ComputeLossIncidence
