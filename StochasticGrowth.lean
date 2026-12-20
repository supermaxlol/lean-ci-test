import TradeConvergence
import EndogenousContribution
import UncertainRun
import GrowingState

/-! Stage 443: one composed multi-period stochastic run, compared under alternative
governance rules on every shock path.

Shocks `ω : ℕ → Sh` (any type of states, any path) select at each date both
* the market inputs `X (ω t)` of the stage-409 step: losses, output, income, reserves, pool and
  distributions may all depend on the shock (adverse events included), and
* the reinvestment (issuance) rate `rate (ω t) ≥ g0 > 0` of stage 439.

`run ω` alternates the 409 market step and issuance (stage 439 `grow`). Proved for EVERY path:

(i) `stoch_equilibrium`, `stoch_accounting`, `stoch_invariants`, `stoch_units`: at every date
    the 409 equilibrium holds; each enterprise's loss is absorbed exactly by reserve, protection
    pool, owners (limited liability) and write-off; shares sum to 1; resources are positive;
    units grow by `1 + rate (ω t)`.
(ii) `stoch_nonanticipating`: the state at `t` depends only on shocks before `t`.
(iii) Alternative governance rules on the SAME path:
     * `rule_pro_rata` (`lam = 1`): without secondary trade every share stays at its initial
       value forever: initial concentration is permanent;
     * `rule_mixed_converges` (`lam < 1`): without secondary trade every share converges to
       `1/n` on every path;
     * `rule_mixed_trade`: with secondary trade moving shares by at most `E` per date, the
       distance from `1/n` is at most `ρ^t·(initial) + Eρ/(1−ρ)` on every path;
     * `rule_incentives`: the pro-rata rule gives the stronger contribution incentive (stage
       442), so the comparison is a trade-off, not a ranking.
(iv) `two_state_rho`: in the two-state instance (rates 1 and 1/2, `lam = 1/2`) the
     contraction factor is `ρ = 5/6`.

Not proved: a probability law over paths (results hold path by path, which is stronger than
almost-sure results but says nothing about expectations), and gating by evidence inside this
growing run (stage 430 does gating for fixed units). -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace StochasticGrowth
open CanonicalState GrowingState ShareConvergence

variable {H J S Sh : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
  (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
  (X : Sh → Inputs H J S) (init : GState H J)

include hg0 hr in
theorem rate_nonneg (s : Sh) : 0 ≤ rate s := hg0.le.trans (hr s)

/-- The composed stochastic run under issuance rule `lam`. -/
def run (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ω : ℕ → Sh) : ℕ → GState H J :=
  grow (fun t => rate (ω t)) (fun t => rate_nonneg rate hg0 hr (ω t)) lam hl0 hl1
    (fun t => X (ω t)) init

variable (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ω : ℕ → Sh)

theorem stoch_equilibrium (t : ℕ) :
    let g := run rate hg0 hr X init lam hl0 hl1 ω t
    OwnershipPositive.IsEquilibrium (X (ω t)).data g.s.resources g.s.ownership g.N
      (market g.hN (X (ω t)) g.s).1 (market g.hN (X (ω t)) g.s).2.1
      (market g.hN (X (ω t)) g.s).2.2 :=
  grow_equilibrium (fun t => rate (ω t)) (fun t => rate_nonneg rate hg0 hr (ω t)) lam hl0 hl1
    (fun t => X (ω t)) init t

theorem stoch_accounting (t : ℕ) (j : J) :
    let g := run rate hg0 hr X init lam hl0 hl1 ω t
    CycleWaterfall.reserveUse (X (ω t)).loss g.s.reserve j
      + FundedProtection.payout
          (CycleWaterfall.pool (X (ω t)).loss g.s.reserve g.s.pool g.s.pool_nonneg) j
      + CycleResolution.limitedLoss (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
          g.s.pool_nonneg j
      + CycleResolution.writeOff (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
          g.s.pool_nonneg j = (X (ω t)).loss j :=
  step_accounting _ _ j

theorem stoch_invariants (t : ℕ) :
    (∀ j, ∑ i, sh (run rate hg0 hr X init lam hl0 hl1 ω t) j i = 1) ∧
      ∀ i, 0 < (run rate hg0 hr X init lam hl0 hl1 ω t).s.resources i :=
  grow_invariants _ _ lam hl0 hl1 _ init t

theorem stoch_units (t : ℕ) (j : J) :
    (run rate hg0 hr X init lam hl0 hl1 ω (t + 1)).N j
      = (1 + rate (ω t)) * (run rate hg0 hr X init lam hl0 hl1 ω t).N j := rfl

theorem stoch_nonanticipating (ω' : ℕ → Sh) :
    ∀ t, (∀ k < t, ω k = ω' k) →
      run rate hg0 hr X init lam hl0 hl1 ω t = run rate hg0 hr X init lam hl0 hl1 ω' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := stoch_nonanticipating ω' t fun k hk => h k (Nat.lt_succ_of_lt hk)
    show issue (rate (ω t)) lam (rate_nonneg rate hg0 hr (ω t)) hl0 hl1
        (mstep (X (ω t)) (run rate hg0 hr X init lam hl0 hl1 ω t)) =
      issue (rate (ω' t)) lam (rate_nonneg rate hg0 hr (ω' t)) hl0 hl1
        (mstep (X (ω' t)) (run rate hg0 hr X init lam hl0 hl1 ω' t))
    rw [ih, h t (Nat.lt_succ_self t)]

/-- No secondary trade along the path. -/
def NoTrade (ω : ℕ → Sh) : Prop :=
  ∀ t, (market (run rate hg0 hr X init lam hl0 hl1 ω t).hN (X (ω t))
    (run rate hg0 hr X init lam hl0 hl1 ω t).s).2.2
      = (run rate hg0 hr X init lam hl0 hl1 ω t).s.ownership

/-- Rule A, pro rata: initial shares are permanent on every path. -/
theorem rule_pro_rata (hnt : NoTrade rate hg0 hr X init 1 zero_le_one le_rfl ω)
    (t : ℕ) (j : J) (i : H) :
    sh (run rate hg0 hr X init 1 zero_le_one le_rfl ω t) j i = sh init j i := by
  rw [run, grow_path _ _ 1 zero_le_one le_rfl _ init j i hnt t]
  exact pro_rata_fixed _ (fun t => rate_nonneg rate hg0 hr (ω t)) _ _ t

/-- Rule B, mixed (`lam < 1`): shares converge to equality on every path. -/
theorem rule_mixed_converges (hlt : lam < 1)
    (hnt : NoTrade rate hg0 hr X init lam hl0 hl1 ω) (j : J) (i : H) :
    Tendsto (fun t => sh (run rate hg0 hr X init lam hl0 hl1 ω t) j i) atTop
      (𝓝 (1 / Fintype.card H)) :=
  grow_converges _ _ lam hl0 hl1 _ init j i hnt hg0 (fun t => hr (ω t)) hlt

/-- Rule B with bounded secondary trade, on every path. -/
theorem rule_mixed_trade (hlt : lam < 1) {E : ℝ} (j : J) (i : H)
    (hE : ∀ t, |sh (mstep (X (ω t)) (run rate hg0 hr X init lam hl0 hl1 ω t)) j i
      - sh (run rate hg0 hr X init lam hl0 hl1 ω t) j i| ≤ E) (t : ℕ) :
    |sh (run rate hg0 hr X init lam hl0 hl1 ω t) j i - 1 / Fintype.card H|
      ≤ rho g0 lam ^ t * |sh init j i - 1 / Fintype.card H| + E * rho g0 lam / (1 - rho g0 lam) :=
  TradeConvergence.grow_trade_bound _ _ lam hl0 hl1 _ init j i hg0 (fun t => hr (ω t)) hlt hE t

include hg0 in
omit [Fintype H] [Fintype J] [Fintype S] [Nonempty H] in
/-- The comparison is a trade-off: pro rata gives the stronger contribution incentive. -/
theorem rule_incentives {θ k n : ℝ} (hθ : 0 < θ) (hn : 1 < n) (hlt : lam < 1) :
    EndogenousContribution.m θ k lam n < EndogenousContribution.m θ k 1 n ∧
      rho g0 lam < rho g0 1 :=
  EndogenousContribution.tradeoff hθ hn hg0 hlt

omit [Fintype H] [Fintype J] [Fintype S] [Nonempty H] in
/-- Two-state instance: rates 1 (good) and 1/2 (bad), `lam = 1/2`, so `g0 = 1/2`, `ρ = 5/6`. -/
theorem two_state_rho :
    (∀ b : Bool, (1 / 2 : ℝ) ≤ (if b then 1 else 1 / 2)) ∧ rho (1 / 2) (1 / 2) = 5 / 6 := by
  refine ⟨fun b => by cases b <;> norm_num, by norm_num [rho]⟩


/-- Witness (Stage 443): `stoch_invariants` and `stoch_units` on the shared
model with two-state rates `1` (good) and `1 / 2` (bad), mixed rule
`lam = 1 / 2` and the constant good path: at date `2` shares sum to `1`
with positive resources, and units double from `6` to `12` at date `1`. -/
theorem stage443_witness_stoch_invariants_units :
    (∀ j : Unit, ∑ i : Fin 2,
        sh (run (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs)
          GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
          (fun _ : ℕ => true) 2) j i = 1) ∧
      (∀ i : Fin 2,
        0 < (run (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs)
          GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
          (fun _ : ℕ => true) 2).s.resources i) ∧
      (run (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs)
          GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
          (fun _ : ℕ => true) 1).N () = 12 := by
  refine ⟨(stoch_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ GrowingState.stage439GState
      ((1 : ℝ) / 2) (by norm_num) (by norm_num) (fun _ : ℕ => true) 2).1,
    (stoch_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ GrowingState.stage439GState
      ((1 : ℝ) / 2) (by norm_num) (by norm_num) (fun _ : ℕ => true) 2).2, ?_⟩
  rw [stoch_units (g0 := (1 : ℝ) / 2) _ (by norm_num) (fun b : Bool => by cases b <;> norm_num) _
    GrowingState.stage439GState ((1 : ℝ) / 2) (by norm_num) (by norm_num)
    (fun _ : ℕ => true) 0 ()]
  norm_num [run, GrowingState.grow, GrowingState.stage439GState]

/-- NEGATIVE (Stage 443): dropping the named hypothesis `hr`
(`g0 ≤ rate s` for every shock, with `g0 = 1 / 2`) in the same two-state
model: a rate of `-2` in the good state violates the bound and would take
units from `6` to `-6`, so unit positivity fails. -/
theorem stage443_negative_drop_rate_bound :
    ¬ (∀ b : Bool, (1 : ℝ) / 2 ≤ (fun _ : Bool => (-2 : ℝ)) b) ∧
      (1 + (-2 : ℝ)) * GrowingState.stage439GState.N () = -6 := by
  constructor
  · intro h
    have htrue := h true
    norm_num at htrue
  · norm_num [GrowingState.stage439GState]

end StochasticGrowth

#print axioms StochasticGrowth.stoch_equilibrium
#print axioms StochasticGrowth.stoch_accounting
#print axioms StochasticGrowth.stoch_invariants
#print axioms StochasticGrowth.stoch_units
#print axioms StochasticGrowth.stoch_nonanticipating
#print axioms StochasticGrowth.rule_pro_rata
#print axioms StochasticGrowth.rule_mixed_converges
#print axioms StochasticGrowth.rule_mixed_trade
#print axioms StochasticGrowth.rule_incentives
#print axioms StochasticGrowth.two_state_rho
#print axioms StochasticGrowth.stage443_witness_stoch_invariants_units
#print axioms StochasticGrowth.stage443_negative_drop_rate_bound
