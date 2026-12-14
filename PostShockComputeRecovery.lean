/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticComputeCapitalPolicy
import ComputeWorkloadScheduling
import ComputeReserveOptimization
import ComputeFirmBudgetPath
import UnequalPatienceComputeGE
import ComputeDemandMarkovProcess

/-!
# Post-shock compute recovery (Stage 1205)

Stage 1190 gave a Markov replacement policy and an invariant band for
compute capital; Stage 1191/1152 gave backlog accounting; Stage 1199
gave an optimal reserve; Stage 1181 gave ownership concentration under
unequal patience; Stage 1187 gave the persistence rate of the shock
law. This stage asks what happens after a bad state has already hit:
how fast the stock rebuilds, whether the backlog clears, what
refilling the reserve costs, who owns the recovered economy, and when
recovery fails because the next shock arrives first.

Recovery is stated pathwise, on histories without further bad states,
in the quantifier discipline of Stage 1192. No law on histories is
constructed, so no recovery probability is claimed.

* `recoveryTime`, `recoveryTime_spec`: first date the stock is within
  `ε` of a target, when such a date exists.
* `capital_recovery_path`: from a post-shock stock below the lower
  edge `Ilo / δhi` of Stage 1190's invariant band, the gap to that
  edge contracts by at least the factor `1 - δhi` per date on every
  history, the stock stays below the band's upper edge, and the lower
  edge is reached to within any `ε > 0` in finite steps. The bound is
  an explicit function of the initial gap and the replacement floor.
* `backlog_clearance`: recovery of stock is not recovery of service.
  If spare capacity exceeds arrivals by a margin `ε > 0` at every
  date, a work-conserving backlog falls by at least `ε` per date and
  clears in finite steps; if arrivals exceed capacity by `ε` at every
  date, the backlog grows at least linearly under every schedule
  (Stage 1152 `persistent_overload_diverges`).
* `reserve_refill_tradeoff`: refilling the reserve is paid for inside
  Stage 1149's budget identity — distributions plus capex plus the
  reserve refill equal net inflows less the change in cash plus
  reserve earmarking less reserve draws, so a refill of at least
  `r` with non-falling cash caps distributions plus capex at net
  inflows less `r` plus earmarking less draws.
  The refill target exists as Stage 1199's optimal reserve.
* `ownership_drift_recovery`: aggregates can recover while ownership
  does not. Under unequal patience with every unit sold, the most
  patient type's share tends to one and every less patient type's
  share tends to zero (Stage 1181 `patient_concentration`), falling
  below its pre-shock level at some date, even on a path where
  compute capital converges back to its target.
* `law_recovery_rate`: the shock law returns toward stationarity at
  rate `|1 - p - q|^n` (Stage 1187 `persistence_gap`, Stage 1041
  `iterate_gap`); combined with a capital gap contracting at
  `1 - δhi`, the aggregate gap is bounded by the slower of the two
  rates, `max |1 - p - q| (1 - δhi)`, to the power `n`.
* `recovery_not_restoration` (NEGATIVE): recovery is not restoration.
  A less patient type's share does not return to its positive
  pre-shock level — its limit is zero — and capacity scrapped in the
  bad state (Stage 1188 `scrap_region`) has zero continuation value
  with positive stationary mass. The post-shock stationary allocation
  differs from the pre-shock one; resilience as return to the
  identical state is false in general.
* `repeated_shocks_no_recovery` (NEGATIVE): if every date is a bad
  state with outflow at least `δbad` and investment at most `I`, the
  stock is bounded by the bad-regime ceiling `I / δbad` plus a
  geometrically decaying term. When `I / δbad` lies below the
  pre-shock target, the stock falls below target in finite steps:
  recovery time against return time is the exact criterion, and here
  the return time wins.
* `degenerate_recovery`: with a constant outflow rate and constant
  investment, the gap to `I / δ` contracts by exactly `1 - δ` per
  date — the deterministic benchmark (Stage 1185) inside the
  stochastic statement.

**Built on.** Stage 1190 (`Policy`, `pathKc`, `stepKc`,
`band_invariant_compute`), Stage 1188 (`TechShock`, `δcS`,
`scrap_region`, `scrapMass`), Stage 1152 (`Schedule`, `WorkConserving`,
`persistent_overload_diverges`), Stage 1149 (`Budget`,
`budget_identity`, `reserve_step`), Stage 1199
(`optimal_reserve_exists`), Stage 1181 (`sharePath`,
`patient_concentration`), Stage 1187 (`persistence_gap`).

**Status: PARTIAL.** Recovery paths are conditional on histories
without further bad states; the unconditional recovery probability
needs a measure on histories, which is not constructed. Stage 1204
`ComputeSystemViability` is not landed at drafting time, so system
viability is not cited; the legs here are stated against Stages
1190/1152/1149/1199/1181/1187 directly and can be re-read against
1204's kernel when it lands. The refill frontier is the budget
identity plus the existence of Stage 1199's target; an optimum over
refill speed under a stated smoothing cost is not claimed. Ownership
drift uses the `lam = 1` concentration leg of Stage 1181; partial
issuance drift rates are not stated.

**Not claimed.** Any number about a real economy; any almost-sure or
in-probability recovery statement.
-/

namespace PostShockComputeRecovery

open Filter Topology
open StochasticComputeCapitalPolicy ComputeTechnologyMarkovShocks
open ComputeWorkloadScheduling UnequalPatienceComputeGE

variable {S I : Type*} [Fintype S] [Fintype I]

/-- First date at which the stock path `Kc` is within `ε` of the
target `Kstar`, as the infimum of the set of such dates. Meaningful
when such a date exists; see `recoveryTime_spec`. -/
noncomputable def recoveryTime (Kc : ℕ → ℝ) (Kstar ε : ℝ) : ℕ :=
  sInf {t | |Kc t - Kstar| ≤ ε}

/-- **The recovery time is attained and minimal** whenever some date
reaches the `ε`-neighbourhood of the target. -/
theorem recoveryTime_spec (Kc : ℕ → ℝ) (Kstar ε : ℝ)
    (hex : ∃ t, |Kc t - Kstar| ≤ ε) :
    |Kc (recoveryTime Kc Kstar ε) - Kstar| ≤ ε ∧
      ∀ t, |Kc t - Kstar| ≤ ε → recoveryTime Kc Kstar ε ≤ t := by
  obtain ⟨t₀, ht₀⟩ := hex
  have hmem : sInf {t | |Kc t - Kstar| ≤ ε}
      ∈ {t | |Kc t - Kstar| ≤ ε} :=
    Nat.sInf_mem ⟨t₀, ht₀⟩
  exact ⟨hmem, fun t ht => Nat.sInf_le ht⟩

/-- **Capital recovery path (pathwise).** From a post-shock stock at
or below the lower edge `Ilo / δhi` of Stage 1190's invariant band,
with outflow rates in `[δlo, δhi]` and policy investment in
`[Ilo, Ihi]` in every state, the gap to the lower edge contracts by
at least the factor `1 - δhi` per date on every history, the stock
never exceeds the band's upper edge `Ihi / δlo`, and the lower edge
is reached to within any `ε > 0` in finite steps. The recovery bound
is the initial gap times `(1 - δhi)^t`: shock size in the gap,
policy in the rate. -/
theorem capital_recovery_path (tech : TechShock S) (π : Policy S)
    (h : ℕ → S) (Kc0 Ilo Ihi δlo δhi : ℝ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ δcS tech s ∧ δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi)
    (hK0 : 0 ≤ Kc0) (hbelow : Kc0 ≤ Ilo / δhi) :
    (∀ t, 0 ≤ pathKc tech π h Kc0 t ∧
        pathKc tech π h Kc0 t ≤ Ihi / δlo ∧
        Ilo / δhi - pathKc tech π h Kc0 t
          ≤ (1 - δhi) ^ t * (Ilo / δhi - Kc0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, Ilo / δhi - ε ≤ pathKc tech π h Kc0 t ∧
        pathKc tech π h Kc0 t ≤ Ihi / δlo := by
  have hδhi0 : 0 < δhi := lt_of_lt_of_le hδlo hδle
  have hIhi0 : 0 ≤ Ihi := le_trans hIlo hIhi
  have hupper0 : Kc0 ≤ Ihi / δlo :=
    le_trans hbelow (by
      rw [div_le_div_iff₀ hδhi0 hδlo]
      exact mul_le_mul hIhi hδle hδlo.le hIhi0)
  have hmain : ∀ t, 0 ≤ pathKc tech π h Kc0 t ∧
      pathKc tech π h Kc0 t ≤ Ihi / δlo ∧
      Ilo / δhi - pathKc tech π h Kc0 t
        ≤ (1 - δhi) ^ t * (Ilo / δhi - Kc0) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hK0, hupper0, ?_⟩
      show Ilo / δhi - Kc0 ≤ (1 - δhi) ^ 0 * (Ilo / δhi - Kc0)
      rw [pow_zero, one_mul]
    | succ t ih =>
      obtain ⟨hKnn, hKup, hgap⟩ := ih
      have hstep : pathKc tech π h Kc0 (t + 1)
          = (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
            + π (h t) (pathKc tech π h Kc0 t) := by
        rw [pathKc]
        rfl
      have hδt := hδ (h t)
      have hIt := hI (h t) (pathKc tech π h Kc0 t)
      have hcoeff : 0 ≤ 1 - δhi := by linarith
      have hkey_lo : (1 - δhi) * (Ilo / δhi) + Ilo = Ilo / δhi := by
        field_simp
        ring
      have hkey_hi : (1 - δlo) * (Ihi / δlo) + Ihi = Ihi / δlo := by
        field_simp
        ring
      have h1 : (1 - δhi) * pathKc tech π h Kc0 t
          ≤ (1 - δcS tech (h t)) * pathKc tech π h Kc0 t :=
        mul_le_mul_of_nonneg_right (by linarith [hδt.2]) hKnn
      have h3 : (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
          ≤ (1 - δlo) * pathKc tech π h Kc0 t :=
        mul_le_mul_of_nonneg_right (by linarith [hδt.1]) hKnn
      have h4 : (1 - δlo) * pathKc tech π h Kc0 t
          ≤ (1 - δlo) * (Ihi / δlo) :=
        mul_le_mul_of_nonneg_left hKup (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]
        have hnn : 0 ≤ (1 - δcS tech (h t)) * pathKc tech π h Kc0 t :=
          mul_nonneg (by linarith [hδt.2]) hKnn
        linarith [hIt.1]
      · rw [hstep]
        linarith [h3, h4, hIt.2, hkey_hi.le]
      · rw [hstep, pow_succ']
        have hgap' : (1 - δhi) * (Ilo / δhi - pathKc tech π h Kc0 t)
            ≤ (1 - δhi) * ((1 - δhi) ^ t * (Ilo / δhi - Kc0)) :=
          mul_le_mul_of_nonneg_left hgap hcoeff
        linarith [h1, hIt.1, hkey_lo.le, hgap']
  refine ⟨hmain, fun ε hε => ?_⟩
  have htend : Tendsto
      (fun t => (1 - δhi) ^ t * (Ilo / δhi - Kc0)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 - δhi by linarith) (show 1 - δhi < 1 by linarith)
    simpa using hpow.mul_const (Ilo / δhi - Kc0)
  obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  exact ⟨t, by
    have hgap := (hmain t).2.2
    linarith, (hmain t).2.1⟩

/-- **Backlog clearance.** Recovery of the stock is not recovery of
service. If capacity exceeds arrivals by a margin `ε > 0` at every
date, a work-conserving backlog falls by at least `ε` per date until
it clears, and clears in finite steps. If arrivals exceed capacity
by `ε` at every date, the backlog grows at least linearly under every
schedule (Stage 1152 `persistent_overload_diverges`): no reordering
fixes a physical capacity shortfall, and a rebuilt stock behind a
permanently overloaded queue has not recovered service. -/
theorem backlog_clearance {W C Sv B : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    (WorkConserving W C Sv B → (∀ s, W s + ε ≤ C s) → ∀ t₀ n : ℕ,
        B (t₀ + n) ≤ max (B t₀ - n * ε) 0 ∧ ∃ m, B (t₀ + m) = 0) ∧
      (Schedule W C Sv B → (∀ s, C s + ε ≤ W s) → ∀ t : ℕ,
        B 0 + ε * t ≤ B t) := by
  constructor
  · intro hwc hspare t₀
    have hdrain : ∀ n : ℕ, B (t₀ + n) ≤ max (B t₀ - n * ε) 0 := by
      intro n
      induction n with
      | zero =>
        simp only [add_zero, Nat.cast_zero, zero_mul, sub_zero]
        exact le_max_left _ _
      | succ n ih =>
        have hstep : B (t₀ + (n + 1)) ≤ max (B (t₀ + n) - ε) 0 := by
          rw [show t₀ + (n + 1) = (t₀ + n) + 1 by omega,
            hwc.1.2.2.2, hwc.2]
          rcases le_total (B (t₀ + n) + W (t₀ + n)) (C (t₀ + n)) with hle | hle
          · rw [min_eq_left hle]
            simp only [sub_self]
            exact le_max_right _ _
          · rw [min_eq_right hle]
            have hsp := hspare (t₀ + n)
            exact le_max_of_le_left (by linarith)
        refine le_trans hstep ?_
        rcases le_total (B t₀ - n * ε) 0 with hle | hle
        · rw [max_eq_right hle] at ih
          have hB := (hwc.1.1 (t₀ + n)).2.2.2
          have hB0 : B (t₀ + n) = 0 := le_antisymm ih hB
          rw [hB0]
          simp only [zero_sub]
          rw [max_eq_right (by linarith : -ε ≤ 0)]
          exact le_max_right _ _
        · rw [max_eq_left hle] at ih
          have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
          rw [hcast]
          apply max_le
          · exact le_max_of_le_left (by linarith)
          · exact le_max_right _ _
    intro n
    refine ⟨hdrain n, ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (B t₀ / ε)
    refine ⟨m, le_antisymm ?_ ((hwc.1.1 (t₀ + m)).2.2.2)⟩
    have hm' : B t₀ ≤ m * ε := by
      have := (div_lt_iff₀ hε).mp hm
      linarith
    have := hdrain m
    rw [max_eq_right (by linarith : B t₀ - m * ε ≤ 0)] at this
    exact this
  · intro hsched hover t
    exact persistent_overload_diverges (W := W) (C := C) (S := Sv)
      (B := B) hsched hε hover t

/-- **Reserve refill trade-off.** The refill target exists (Stage 1199
`optimal_reserve_exists`), and refilling toward it is paid for inside
Stage 1149's budget identity: distributions plus capex plus the
reserve refill equal net inflows less the change in cash plus reserve
earmarking less reserve draws. A refill of at least `r` at a date
when cash does not fall caps distributions plus capex at net inflows
less `r` plus earmarking less draws.
Refill speed, distributions and replacement compete for the same
receipts; there is no separate recovery fund. -/
theorem reserve_refill_tradeoff {S' : Type*} [Fintype S']
    {μ L : S' → ℝ} (hμ : MarkovStationary.Law μ) {κ Bnd : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hL0 : ∀ s, 0 ≤ L s)
    (hLB : ∀ s, L s ≤ Bnd) (hB : 0 ≤ Bnd)
    (b : ComputeFirmBudgetPath.Budget) (t : ℕ) (r : ℝ)
    (hrefill : r ≤ b.reserve (t + 1) - b.reserve t)
    (hcash : b.cash t ≤ b.cash (t + 1)) :
    (∃ Rstar, 0 ≤ Rstar ∧ Rstar ≤ Bnd ∧
        ∀ R, ComputeReserveOptimization.reserveCost μ L κ Rstar
          ≤ ComputeReserveOptimization.reserveCost μ L κ R) ∧
      b.distributions t + b.capex t + (b.reserve (t + 1) - b.reserve t)
        = b.receipts t + b.resaleProceeds t + b.financeIn t
          - b.inputCost t - b.wages t - b.maintenance t
          - (b.cash (t + 1) - b.cash t) + b.reserveIn t
          - b.reserveDraw t ∧
      b.distributions t + b.capex t
        ≤ b.receipts t + b.resaleProceeds t + b.financeIn t
          - b.inputCost t - b.wages t - b.maintenance t
          - r + b.reserveIn t - b.reserveDraw t := by
  have hb := ComputeFirmBudgetPath.budget_identity (b := b) t
  have hr := ComputeFirmBudgetPath.reserve_step (b := b) t
  refine ⟨ComputeReserveOptimization.optimal_reserve_exists
      (μ := μ) (L := L) (κ := κ) (B := Bnd) hμ hκ0 hκ1 hL0 hLB hB,
    by linarith [hb, hr], by linarith [hb, hr, hrefill, hcash]⟩

/-- **Ownership drift during recovery.** Aggregates can recover while
ownership does not. On a path where compute capital converges back to
its target, unequal patience with every unit sold still concentrates
ownership on the most patient type: its share is monotone and tends
to one, every less patient type's share tends to zero and falls below
its pre-shock level at some date (Stage 1181
`patient_concentration`). Households that could not buy during the
bad state do not get their share back when the stock rebuilds. -/
theorem ownership_drift_recovery [Nonempty I] {γ : ℝ} {β x0 : I → ℝ}
    {i : I} (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (Kc : ℕ → ℝ) (Kstar : ℝ)
    (hKc : Tendsto Kc atTop (𝓝 Kstar)) :
    Tendsto Kc atTop (𝓝 Kstar) ∧
      Monotone (fun t => sharePath γ 1 β x0 t i) ∧
      Tendsto (fun t => sharePath γ 1 β x0 t i) atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => sharePath γ 1 β x0 t j)
          atTop (𝓝 0) ∧
        (0 < x0 j → ∃ t, sharePath γ 1 β x0 t j < x0 j) := by
  obtain ⟨hmono, hvanish, hone⟩ := patient_concentration (γ := γ)
    (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  refine ⟨hKc, hmono, hone, fun j hj => ⟨hvanish j hj, fun hxj => ?_⟩⟩
  obtain ⟨t, ht⟩ := ((hvanish j hj).eventually (gt_mem_nhds hxj)).exists
  exact ⟨t, by simpa using ht⟩

/-- **Law recovery rate.** The expected-spending gap of the two-state
shock law is multiplied by `(1 - p - q) ^ n` after `n` steps (Stage
1187 `persistence_gap`) and converges when `0 < p + q < 2`. If the
capital gap contracts at rate `1 - δhi`, the sum of the two gaps is
bounded by the slower rate, `max |1 - p - q| (1 - δhi)`, to the power
`n`, times the initial gaps: aggregate recovery inherits whichever
recovery is slower, law or capital. -/
theorem law_recovery_rate {p q a b x δhi G : ℝ} (h : 0 < p + q)
    (hG : 0 ≤ G) (hδhi : 0 ≤ 1 - δhi) (gapKc : ℕ → ℝ)
    (hgap : ∀ n, gapKc n ≤ (1 - δhi) ^ n * G) (n : ℕ) :
    (((MarkovShocks.step p q)^[n] x) * a
        + (1 - (MarkovShocks.step p q)^[n] x) * b
        - MarkovShocks.mean p q a b
      = (1 - p - q) ^ n
        * (x * a + (1 - x) * b - MarkovShocks.mean p q a b)) ∧
      |(MarkovShocks.step p q)^[n] x * a
          + (1 - (MarkovShocks.step p q)^[n] x) * b
          - MarkovShocks.mean p q a b| + gapKc n
        ≤ (max |1 - p - q| (1 - δhi)) ^ n
          * (|x * a + (1 - x) * b - MarkovShocks.mean p q a b| + G) ∧
      (p + q < 2 →
        Tendsto
          (fun m => ((MarkovShocks.step p q)^[m] x) * a
            + (1 - (MarkovShocks.step p q)^[m] x) * b)
          atTop (𝓝 (MarkovShocks.mean p q a b))) := by
  obtain ⟨hformula, hconv⟩ := ComputeDemandMarkovProcess.persistence_gap
    (p := p) (q := q) (a := a) (b := b) (x := x) h n
  refine ⟨hformula, ?_, hconv⟩
  have hpow1 : |1 - p - q| ^ n ≤ (max |1 - p - q| (1 - δhi)) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n
  have hpow2 : (1 - δhi) ^ n ≤ (max |1 - p - q| (1 - δhi)) ^ n :=
    pow_le_pow_left₀ hδhi (le_max_right _ _) n
  have hinit : (0 : ℝ)
      ≤ |x * a + (1 - x) * b - MarkovShocks.mean p q a b| :=
    abs_nonneg _
  have h1 : |(MarkovShocks.step p q)^[n] x * a
        + (1 - (MarkovShocks.step p q)^[n] x) * b
        - MarkovShocks.mean p q a b|
      ≤ (max |1 - p - q| (1 - δhi)) ^ n
        * |x * a + (1 - x) * b - MarkovShocks.mean p q a b| := by
    rw [hformula, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hpow1 hinit
  have h2 : gapKc n
      ≤ (max |1 - p - q| (1 - δhi)) ^ n * G :=
    le_trans (hgap n) (mul_le_mul_of_nonneg_right hpow2 hG)
  calc |(MarkovShocks.step p q)^[n] x * a
          + (1 - (MarkovShocks.step p q)^[n] x) * b
          - MarkovShocks.mean p q a b| + gapKc n
      ≤ (max |1 - p - q| (1 - δhi)) ^ n
          * |x * a + (1 - x) * b - MarkovShocks.mean p q a b|
        + (max |1 - p - q| (1 - δhi)) ^ n * G := add_le_add h1 h2
    _ = (max |1 - p - q| (1 - δhi)) ^ n
          * (|x * a + (1 - x) * b - MarkovShocks.mean p q a b| + G) := by
        ring

/-- **NEGATIVE: recovery is not restoration.** A less patient type's
share does not return to its positive pre-shock level — its limit
under unequal patience is zero, not `x0 j` — and capacity scrapped in
the bad state has zero continuation value while carrying positive
stationary mass (Stage 1188 `scrap_region`). Ownership drift plus
scrapped capacity make the post-shock stationary allocation differ
from the pre-shock one. Resilience as return to the identical state
is false in general; what recovers is a viable allocation, not the
same allocation. -/
theorem recovery_not_restoration [Nonempty I] {γ : ℝ} {β x0 : I → ℝ}
    {i j : I} (hγ : 0 ≤ γ) (hβ : ∀ k, 0 < β k)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ k, k ≠ i → β k < β i) (hj : j ≠ i) (hxj : 0 < x0 j)
    (tech : TechShock S) (c : S → ℝ) (q u δh ρ : ℝ)
    (hr : 0 < δh + ρ) (μ : S → ℝ) (hμ : MarkovStationary.Law μ)
    (s : S) (hs : c s < u) (hμs : 0 < μ s) :
    ¬ Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 (x0 j)) ∧
      0 < scrapMass μ c u ∧
      max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0 = 0 := by
  obtain ⟨-, hvanish, -⟩ := patient_concentration (γ := γ) (β := β)
    (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  have hscrap := scrap_region tech c q u δh ρ hr μ hμ
  refine ⟨fun hcon => ?_, hscrap.2.2.2.2 s hs hμs,
    (hscrap.1 s hs).2.2.1⟩
  have huniq := tendsto_nhds_unique (hvanish j hj) hcon
  linarith

/-- **NEGATIVE: repeated shocks, no recovery.** If every date is a bad
state — outflow at least `δbad`, investment at most `I` — the stock
is bounded by the bad-regime ceiling `I / δbad` plus a geometrically
decaying term, on every history. When the ceiling lies below the
pre-shock target `Kstar`, the stock falls below target in finite
steps and the gap to the ceiling only shrinks: capital ratchets
down. Recovery time against return time is the exact criterion;
`capital_recovery_path` is the other side, where the investment floor
against the outflow ceiling puts the band edge above the post-shock
stock. -/
theorem repeated_shocks_no_recovery (tech : TechShock S) (π : Policy S)
    (h : ℕ → S) (Kc0 I δbad Kstar : ℝ)
    (hδbad : 0 < δbad) (hδbad1 : δbad ≤ 1)
    (hδ : ∀ t, δbad ≤ δcS tech (h t) ∧ δcS tech (h t) ≤ 1)
    (hI : ∀ s Kc, 0 ≤ π s Kc ∧ π s Kc ≤ I)
    (hK0 : 0 ≤ Kc0) (hU : I / δbad < Kstar) :
    (∀ t, 0 ≤ pathKc tech π h Kc0 t ∧
        pathKc tech π h Kc0 t
          ≤ I / δbad + (1 - δbad) ^ t * (Kc0 - I / δbad)) ∧
      ∃ t, pathKc tech π h Kc0 t < Kstar := by
  have hmain : ∀ t, 0 ≤ pathKc tech π h Kc0 t ∧
      pathKc tech π h Kc0 t
        ≤ I / δbad + (1 - δbad) ^ t * (Kc0 - I / δbad) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hK0, ?_⟩
      show Kc0 ≤ I / δbad + (1 - δbad) ^ 0 * (Kc0 - I / δbad)
      rw [pow_zero, one_mul]
      linarith
    | succ t ih =>
      obtain ⟨hKnn, hKup⟩ := ih
      have hstep : pathKc tech π h Kc0 (t + 1)
          = (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
            + π (h t) (pathKc tech π h Kc0 t) := by
        rw [pathKc]
        rfl
      have hδt := hδ t
      have hIt := hI (h t) (pathKc tech π h Kc0 t)
      have hcoeff : 0 ≤ 1 - δbad := by linarith
      have hkey : (1 - δbad) * (I / δbad) + I = I / δbad := by
        field_simp
        ring
      have h1 : (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
          ≤ (1 - δbad) * pathKc tech π h Kc0 t :=
        mul_le_mul_of_nonneg_right (by linarith [hδt.1]) hKnn
      have h2 : (1 - δbad) * pathKc tech π h Kc0 t
          ≤ (1 - δbad)
            * (I / δbad + (1 - δbad) ^ t * (Kc0 - I / δbad)) :=
        mul_le_mul_of_nonneg_left hKup hcoeff
      refine ⟨?_, ?_⟩
      · rw [hstep]
        have hnn : 0 ≤ (1 - δcS tech (h t)) * pathKc tech π h Kc0 t :=
          mul_nonneg (by linarith [hδt.2]) hKnn
        linarith [hIt.1]
      · rw [hstep, pow_succ']
        linarith [h1, h2, hIt.2, hkey.le]
  refine ⟨hmain, ?_⟩
  have htend : Tendsto
      (fun t => (1 - δbad) ^ t * (Kc0 - I / δbad)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 - δbad by linarith)
      (show 1 - δbad < 1 by linarith)
    simpa using hpow.mul_const (Kc0 - I / δbad)
  obtain ⟨t, ht⟩ := (htend.eventually
    (gt_mem_nhds (sub_pos.mpr hU))).exists
  exact ⟨t, by
    have hup := (hmain t).2
    linarith⟩

/-- **Degenerate regression.** With a constant outflow rate `δ` in
every state and constant investment `I`, the gap to the stationary
stock `I / δ` contracts by exactly the factor `1 - δ` per date: the
deterministic transition benchmark of Stage 1185 inside the
stochastic recovery statement, with equality where
`capital_recovery_path` has an inequality. -/
theorem degenerate_recovery (tech : TechShock S) (h : ℕ → S)
    (I Kc0 δ : ℝ) (hδ : ∀ s, δcS tech s = δ) (hδ0 : δ ≠ 0) (t : ℕ) :
    pathKc tech (fun _ _ => I) h Kc0 t - I / δ
      = (1 - δ) ^ t * (Kc0 - I / δ) := by
  induction t with
  | zero =>
    show Kc0 - I / δ = (1 - δ) ^ 0 * (Kc0 - I / δ)
    simp
  | succ t ih =>
    have hstep : pathKc tech (fun _ _ => I) h Kc0 (t + 1)
        = (1 - δ) * pathKc tech (fun _ _ => I) h Kc0 t + I := by
      have hgen : ∀ π : Policy S, pathKc tech π h Kc0 (t + 1)
          = (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
            + π (h t) (pathKc tech π h Kc0 t) := by
        intro π
        rw [pathKc]
        rfl
      rw [hgen (fun _ _ => I), hδ (h t)]
    rw [hstep, pow_succ']
    have hform : (1 - δ) * pathKc tech (fun _ _ => I) h Kc0 t + I - I / δ
        = (1 - δ) * (pathKc tech (fun _ _ => I) h Kc0 t - I / δ) := by
      field_simp
      ring
    rw [hform, ih]
    ring

#print axioms PostShockComputeRecovery.recoveryTime_spec
#print axioms PostShockComputeRecovery.capital_recovery_path
#print axioms PostShockComputeRecovery.backlog_clearance
#print axioms PostShockComputeRecovery.reserve_refill_tradeoff
#print axioms PostShockComputeRecovery.ownership_drift_recovery
#print axioms PostShockComputeRecovery.law_recovery_rate
#print axioms PostShockComputeRecovery.recovery_not_restoration
#print axioms PostShockComputeRecovery.repeated_shocks_no_recovery
#print axioms PostShockComputeRecovery.degenerate_recovery

end PostShockComputeRecovery
