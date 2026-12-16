/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeOperatorEntryExit
import TiedBottleneckRentAllocation
import ComputeCapacityCycles
import ComputeDemandClearing
import ComputeIndustryGE

/-!
# Long-run compute industry equilibrium (Stage 1163)

Wave 2's pieces exist separately: entry and exit (Stage 1157), rationing
(Stage 1159), tied bottleneck rents (Stage 1160), the investment game
(Stage 1161), capacity cycles (Stage 1162), and Wave 1's dated clearing
with stationary existence conditional on supplied spending and
replacement-exact investment (Stage 1155). This stage joins them into
the long-run industry equilibrium: a stationary clearing representative
in which dispatch is at capacity, additions exactly replace outflows
operator by operator, economic profit is zero **after** the per-unit
holding and replacement charge `u j` (not merely operating profit, which
is Stage 1137's `zero_profits`), and no inactive operator faces a price
above its full unit cost. This is the compute-industry analogue of
Stage 1133's long run (`p = c`) with full unit cost `c + u`, where `u`
includes the replacement charge `q * δc`: price covers reproduction of
the industry. That is the Wave 2 form of the clearing-versus-reproduction
distinction (Stage 1155 `clearing_not_reproduction`, Stage 1156
viability).

The regime question is resolved by definition, and stated plainly:
because zero economic profit with `u > 0` requires `p = c + u > c`,
the long-run representative is the **full regime** — every operator
dispatches at capacity (`full` field), so Stage 1155's slack clause
(price equals marginal operating cost) does not bind. Capacity rent
`p - c = u` is exactly what funds holding and replacement. The
stationary representative stands for the constant path of Stage 1155
`stationary_equilibrium_exists`; dated stationarity itself is not
re-proved here.

**Supplied:** spending `M`, operating costs `c j`, holding/replacement
charges `u j` (including `q`, `δc`, holding, and the entry-cost
convention), the operator set, shared capacities `X`, requirements `a`.
**Derived:** the long-run accounts, symmetric existence by construction
with any capacity split, aggregate uniqueness with split indeterminacy,
the funded-replacement price condition, persistent bottleneck rent, the
fixed-entry-cost band, the cycle bridge, and Stage 1133/1137 recovery.

* `long_run_characterisation`: in any long-run equilibrium, spending is
  exactly operating cost plus holding/replacement charges,
  `M = dispatchCost c cap + ∑ j, u j * cap j`, and additions aggregate
  to `δc` times total capacity. Every unit of spending is operating
  cost or reproduction cost; nothing is unexplained.
* `long_run_exists_symmetric`: identical operators, constant spending,
  slack shared inputs: `p* = c + u`, `Ktot* = M / (c + u)`, any split of
  `Ktot*` across operators, additions `δc * cap j`, is a long-run
  equilibrium. The finite-`n` Nash total of Stage 1161 falls short of
  `Ktot*` by exactly `Ktot* / n`; that gap is stated, no limit is
  invoked.
* `long_run_aggregate_unique`: with identical full costs and some
  active operator, price and total capacity are uniquely pinned at
  `c + u` and `M / (c + u)`, while the split is free by the previous
  theorem. Uniqueness of aggregates, indeterminacy of splits.
* `replacement_funded_in_long_run`: rent funds replacement and holding
  without finance-in exactly when `p ≥ c + q * δc + holding`.
  Marginal-cost pricing `p = c` clears and leaves the replacement bill
  unpaid; long-run pricing `p = c + u` clears and reproduces. This is
  the stage's headline sentence.
* `bottleneck_rent_survives_long_run` (NEGATIVE): entry does not compete
  away shared-input rent. With positive shadow price on a shared input,
  input owners earn positive rent in the long-run accounts (Stage 1160
  `rent_accounting_identity`) while operators earn zero economic
  profit. Zero profit is a statement about the reproducible factor,
  not about scarce non-reproduced inputs.
* `fixed_entry_cost_breaks_exact_zero_profit` (NEGATIVE): with a fixed
  per-operator cost `F > 0`, exact zero economic profit cannot also
  cover `F`; price must lie in the band `p ≥ c + u + F / cap`. The
  frictionless long run is the `F = 0` case, labelled as such.
* `cycles_around_long_run`: the long-run capacity is the rest point of
  Stage 1162; myopic investment converges to it exactly inside the
  stability boundary, and at `γ = 2 - δ` the industry cycles around
  the long-run equilibrium without reaching it. Existence does not
  imply dynamic stability.
* `recover_1133_1137`: at `u = 0` the construction recovers Stage 1133
  `long_run_iff` (`p = c`, `Q = M / c`), and Stage 1137 `zero_profits`
  is cited for the one-date identical-operator case. The generalisation
  is exactly `c ↦ c + u` plus replacement-exact additions plus the
  entry boundary.

**Built on.** Stage 1155 (`ClearsAt`, `stationary_equilibrium_exists`,
`clearing_not_reproduction`), Stage 1157 (`EntryEq` boundary form,
`costless_entry_recovers_1133`), Stage 1160
(`rent_accounting_identity`, tied-split indeterminacy), Stage 1162
(`stability_boundary`, `persistent_cycle`), Stage 1133
(`long_run_iff`), Stage 1137 (`zero_profits`, `split_free`).

**Status: PARTIAL.** Symmetric/boundary existence is exact; asymmetric
existence with binding shared inputs is conditional on the shadow-price
interface of Stage 1160; spending `M` is still supplied (household
demand feedback is Waves 3–4); dynamic stability is Stage 1162's
boundary only. This is not the Stage 1186 reproducing-economy
milestone and not general equilibrium existence (Stage 1244).

**Not claimed.** Welfare (Stage 1166), household optimisation, goods
production, or any number about real compute markets.
-/

namespace LongRunComputeIndustryEquilibrium

open scoped BigOperators
open Finset DynamicOperatorMarketClearing CostBasedComputeDispatch
open Filter Topology

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]

/-- Long-run industry equilibrium, stationary representative: dated
clearing at capacity (full regime), replacement-exact additions, zero
economic profit after the holding/replacement charge `u`, and no
inactive operator facing a price above its full unit cost. The `full`
field is the regime resolution: with `u > 0`, zero economic profit
forces `p = c + u > c`, so capacity binds and capacity rent funds
reproduction. -/
structure LongRunEq (c u : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (M δc : ℝ) where
  cap : J → ℝ
  x : J → ℝ
  p : ℝ
  D : ℝ
  additions : J → ℝ
  clears : ClearsAt c cap a X M p D x
  full : ∀ j, x j = cap j
  cap_nonneg : ∀ j, 0 ≤ cap j
  replacement_exact : ∀ j, additions j = δc * cap j
  zero_econ_profit : ∀ j, (p - (c j + u j)) * cap j = 0
  no_entry : ∀ j, cap j = 0 → p ≤ c j + u j

variable {c u : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {M δc : ℝ}

omit [Fintype ι] [DecidableEq J] in
/-- **Long-run accounts.** In any long-run equilibrium, price times
total capacity is spending, spending is exactly operating cost plus
holding/replacement charges, and additions aggregate to the outflow
rate times total capacity. Every unit of spending is operating cost
or reproduction cost. -/
theorem long_run_characterisation (E : LongRunEq c u a X M δc) :
    E.p * ∑ j, E.cap j = M ∧
    M = dispatchCost c E.cap + ∑ j, u j * E.cap j ∧
    ∑ j, E.additions j = δc * ∑ j, E.cap j := by
  obtain ⟨hp, hD, hfeas, -⟩ := E.clears
  obtain ⟨-, hxD, -⟩ := hfeas
  have hcapD : ∑ j, E.cap j = E.D := by
    rw [← hxD]
    exact sum_congr rfl fun j _ => (E.full j).symm
  have hrev : E.p * ∑ j, E.cap j = M := by
    rw [hcapD, hD]
    field_simp [hp.ne']
  refine ⟨hrev, ?_, ?_⟩
  · have hper : ∀ j, E.p * E.cap j = c j * E.cap j + u j * E.cap j := by
      intro j
      have h := E.zero_econ_profit j
      have : (E.p - (c j + u j)) * E.cap j
          = E.p * E.cap j - (c j * E.cap j + u j * E.cap j) := by ring
      rw [this] at h
      linarith
    have hsum : ∑ j, E.p * E.cap j
        = ∑ j, (c j * E.cap j + u j * E.cap j) :=
      Finset.sum_congr rfl fun j _ => hper j
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    rw [hrev] at hsum
    unfold dispatchCost
    linarith [hsum]
  · rw [sum_congr rfl fun j _ => E.replacement_exact j, ← Finset.mul_sum]

omit [Fintype ι] [DecidableEq J] in
/-- **Existence by construction, any split.** Identical operators with
full unit cost `c₀ + u₀ > 0`, spending `M > 0`, and shared inputs slack
at the construction: price `c₀ + u₀`, any nonnegative capacity split
totalling `M / (c₀ + u₀)`, dispatch at capacity and replacement-exact
additions form a long-run equilibrium. The split is free; only the
aggregate is pinned. -/
theorem long_run_exists_symmetric {c₀ u₀ : ℝ} (_hM : 0 < M)
    (hw : 0 < c₀ + u₀) (hu : 0 ≤ u₀)
    (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    (hsum : ∑ j, cap j = M / (c₀ + u₀))
    (hX : ∀ k, ∑ j, a j k * cap j ≤ X k) :
    Nonempty (LongRunEq (fun _ => c₀) (fun _ => u₀) a X M δc) := by
  have hp : (0 : ℝ) < c₀ + u₀ := hw
  refine ⟨⟨cap, cap, c₀ + u₀, M / (c₀ + u₀), fun j => δc * cap j,
    ⟨hp, rfl, ⟨fun j => ⟨hcap j, le_rfl⟩, hsum, hX⟩,
      c₀, fun j => ⟨fun h => absurd h (lt_irrefl c₀),
        fun h => absurd h (lt_irrefl c₀)⟩, by linarith,
      fun h => by
        obtain ⟨j, hj⟩ := h
        exact absurd hj (lt_irrefl (cap j))⟩,
    fun _ => rfl, hcap, fun _ => rfl,
    fun j => by ring,
    fun j _ => le_rfl⟩⟩

/-- **The finite-`n` gap, exact.** Stage 1161's symmetric Nash total
capacity `M * (n - 1) / (n * (c + u))` falls short of long-run capacity
`M / (c + u)` by exactly `M / (n * (c + u))`, one `n`-th of the
long-run total. Entry, not a limit argument, closes the gap. -/
theorem nash_gap_exact {c₀ u₀ n : ℝ} (hM : 0 < M) (hw : 0 < c₀ + u₀)
    (hn : 0 < n) :
    M / (c₀ + u₀) - M * (n - 1) / (n * (c₀ + u₀))
      = M / (n * (c₀ + u₀)) ∧
    M * (n - 1) / (n * (c₀ + u₀)) < M / (c₀ + u₀) := by
  constructor
  · field_simp
    ring
  · have hgap : (0 : ℝ) < M / (n * (c₀ + u₀)) := by positivity
    have h := congrArg (· + M * (n - 1) / (n * (c₀ + u₀)))
      (show M / (c₀ + u₀) - M * (n - 1) / (n * (c₀ + u₀))
        = M / (n * (c₀ + u₀)) from by field_simp; ring)
    simp only [sub_add_cancel] at h
    linarith

omit [Fintype ι] [DecidableEq J] in
/-- **Aggregates pinned, split free.** With identical full costs and
some active operator, any long-run equilibrium has price `c₀ + u₀` and
total capacity `M / (c₀ + u₀)`. Combined with
`long_run_exists_symmetric`, every split of that total is an
equilibrium split: uniqueness of aggregates, indeterminacy of splits,
the dated form of Stage 1137 `split_free`. -/
theorem long_run_aggregate_unique {c₀ u₀ : ℝ}
    (E : LongRunEq (fun _ => c₀) (fun _ => u₀) a X M δc)
    (hact : ∃ j, E.cap j ≠ 0) :
    E.p = c₀ + u₀ ∧ ∑ j, E.cap j = M / (c₀ + u₀) := by
  obtain ⟨j, hj⟩ := hact
  have hp : E.p = c₀ + u₀ := by
    have h := E.zero_econ_profit j
    rcases mul_eq_zero.mp h with h' | h'
    · linarith [sub_eq_zero.mp h']
    · exact absurd h' hj
  refine ⟨hp, ?_⟩
  have hrev := (long_run_characterisation E).1
  rw [hp] at hrev
  have hpne : c₀ + u₀ ≠ 0 := by
    intro h0
    obtain ⟨hpos, -, -, -⟩ := E.clears
    linarith [hp, h0, hpos]
  rw [eq_div_iff hpne]
  linarith [hrev]

/-- **Headline: replacement is funded exactly at full-cost pricing.**
For an operator with capacity `K > 0`, rent covers the replacement
and holding bill `(q * δc + holding) * K` without finance-in exactly
when price covers full unit cost. At marginal-cost pricing `p = c`
the bill is left unpaid whenever it is positive — Stage 1155
`clearing_not_reproduction` in price form. -/
theorem replacement_funded_in_long_run {p c₀ q holding K : ℝ}
    (hK : 0 < K) :
    ((q * δc + holding) * K ≤ (p - c₀) * K ↔
      c₀ + q * δc + holding ≤ p) ∧
    (0 < q * δc + holding →
      ¬ (q * δc + holding) * K ≤ (c₀ - c₀) * K) := by
  constructor
  · constructor
    · intro h
      have := le_of_mul_le_mul_right h hK
      linarith
    · intro h
      apply mul_le_mul_of_nonneg_right _ hK.le
      linarith
  · intro hpos hle
    simp at hle
    nlinarith [mul_pos hpos hK]

omit [DecidableEq J] in
/-- **NEGATIVE: bottleneck rent survives the long run.** Entry of
operators does not compete away shared-input rent: in the Stage 1160
accounts, a shared input with positive shadow price and positive
capacity earns positive rent, and total spending at the threshold
price decomposes into operating cost, input rent and capacity rent.
Operators can earn zero economic profit while grid owners earn
positive rent indefinitely; with tied inputs the split of that rent
remains unpinned (Stage 1160 `tied_split_not_pinned`). -/
theorem bottleneck_rent_survives_long_run {cap x : J → ℝ}
    {μ : ι → ℝ} {lam D : ℝ} {k : ι}
    (hfeas : FeasibleDispatch cap a X D x)
    (hsp : TiedBottleneckRentAllocation.ShadowPrices c cap a X x μ lam)
    (hμ : 0 < μ k) (hXk : 0 < X k) :
    lam * D = dispatchCost c x + ∑ k, μ k * X k +
        ∑ j, TiedBottleneckRentAllocation.capacityRent c a μ lam j
          * cap j ∧
    0 < μ k * X k := by
  exact ⟨(TiedBottleneckRentAllocation.rent_accounting_identity
    hfeas hsp).1, mul_pos hμ hXk⟩

/-- **NEGATIVE: fixed entry cost breaks exact zero profit.** With a
fixed per-operator cost `F > 0` and positive capacity, exact zero
economic profit cannot also cover `F`: price must lie in the explicit
band `p ≥ c₀ + u₀ + F / cap`. The frictionless long run of
`long_run_exists_symmetric` is the `F = 0` case; at finite operator
counts the residual rent is bounded below by the entry-cost scale,
matching Stage 1157's hysteresis band. -/
theorem fixed_entry_cost_breaks_exact_zero_profit
    {p c₀ u₀ F capj : ℝ} (hF : 0 < F) (hcap : 0 < capj) :
    ¬ ((p - (c₀ + u₀)) * capj = 0 ∧ F ≤ (p - (c₀ + u₀)) * capj) ∧
    (F ≤ (p - (c₀ + u₀)) * capj ↔ c₀ + u₀ + F / capj ≤ p) := by
  constructor
  · rintro ⟨h0, hle⟩
    rw [h0] at hle
    linarith
  · constructor
    · intro h
      have h' : F / capj ≤ p - (c₀ + u₀) := by
        rw [div_le_iff₀ hcap]
        linarith [h]
      linarith
    · intro h
      have h' : F / capj ≤ p - (c₀ + u₀) := by linarith
      have := (div_le_iff₀ hcap).mp h'
      linarith [this]

/-- **Existence is not stability.** The long-run capacity
`M / (c₀ + u₀)` is the rest point of Stage 1162's myopic investment:
capacity, price and additions converge to it exactly inside the
stability boundary `|1 - δ - γ| < 1`, and at `γ = 2 - δ` capacity
is an exact two-cycle around it. The industry can cycle around the
long-run equilibrium without reaching it. -/
theorem cycles_around_long_run {c₀ u₀ δ γ K0 : ℝ}
    (hM : 0 < M) (hw : 0 < c₀ + u₀) (hK0 : K0 ≠ M / (c₀ + u₀)) :
    (Tendsto
        (fun t => ComputeCapacityCycles.cycleK δ γ (M / (c₀ + u₀)) K0 t)
        atTop (𝓝 (M / (c₀ + u₀)))
      ∧ Tendsto
        (fun t => M / ComputeCapacityCycles.cycleK δ γ
          (M / (c₀ + u₀)) K0 t)
        atTop (𝓝 (M / (M / (c₀ + u₀))))
      ∧ Tendsto
        (fun t => ComputeCapacityCycles.cycleI δ γ (M / (c₀ + u₀)) K0 t)
        atTop (𝓝 (δ * (M / (c₀ + u₀)))))
      ↔ |1 - δ - γ| < 1 ∧
    ∀ t, ComputeCapacityCycles.cycleK δ (2 - δ) (M / (c₀ + u₀)) K0
        (t + 2)
      = ComputeCapacityCycles.cycleK δ (2 - δ) (M / (c₀ + u₀)) K0 t := by
  have hKs : M / (c₀ + u₀) ≠ 0 := by positivity
  have hstab := ComputeCapacityCycles.stability_boundary
    (δ := δ) (γ := γ) (Kstar := M / (c₀ + u₀)) (K0 := K0) (M := M)
    hK0 hKs
  have hcycle : ∀ t, ComputeCapacityCycles.cycleK δ (2 - δ)
        (M / (c₀ + u₀)) K0 (t + 2)
      = ComputeCapacityCycles.cycleK δ (2 - δ) (M / (c₀ + u₀)) K0 t :=
    fun t => (ComputeCapacityCycles.persistent_cycle
      (δ := δ) (Kstar := M / (c₀ + u₀)) (K0 := K0) (M := M) hK0 t).2.1
  constructor
  · intro h
    exact ⟨hstab.mp h, hcycle⟩
  · intro h
    exact hstab.mpr h.1

omit [Fintype ι] [DecidableEq J] in
/-- **Recovery of Stages 1133 and 1137.** At `u₀ = 0` — no holding or
replacement charge — an active long-run equilibrium is exactly Stage
1133's long run: `p = c₀`, `D = M / c₀` (`long_run_iff` cited). Stage
1137 `zero_profits` is the one-date identical-operator operating-profit
statement this stage generalises by `c ↦ c + u`. -/
theorem recover_1133_1137 {c₀ : ℝ} (hc : 0 < c₀) (hM : 0 < M)
    (E : LongRunEq (fun _ => c₀) (fun _ => 0) a X M δc)
    (hact : ∃ j, E.cap j ≠ 0) :
    E.p = c₀ ∧ E.D = M / c₀ ∧
    ComputeDemandClearing.LongRunEq c₀ M E.p E.D := by
  obtain ⟨hp, -⟩ := long_run_aggregate_unique E hact
  rw [add_zero] at hp
  obtain ⟨hpos, hD, hfeas, -⟩ := E.clears
  have hEq : ComputeDemandClearing.LongRunEq c₀ M E.p E.D := by
    refine ⟨hpos, ?_, ?_, hD⟩
    · rw [hD]
      positivity
    · intro Q' hQ'
      rw [hp]
      simp
  obtain ⟨hp', hD'⟩ := (ComputeDemandClearing.long_run_iff hc hM).mp hEq
  exact ⟨hp', hD', hEq⟩

end LongRunComputeIndustryEquilibrium

#print axioms LongRunComputeIndustryEquilibrium.long_run_characterisation
#print axioms LongRunComputeIndustryEquilibrium.long_run_exists_symmetric
#print axioms LongRunComputeIndustryEquilibrium.nash_gap_exact
#print axioms LongRunComputeIndustryEquilibrium.long_run_aggregate_unique
#print axioms LongRunComputeIndustryEquilibrium.replacement_funded_in_long_run
#print axioms LongRunComputeIndustryEquilibrium.bottleneck_rent_survives_long_run
#print axioms LongRunComputeIndustryEquilibrium.fixed_entry_cost_breaks_exact_zero_profit
#print axioms LongRunComputeIndustryEquilibrium.cycles_around_long_run
#print axioms LongRunComputeIndustryEquilibrium.recover_1133_1137
