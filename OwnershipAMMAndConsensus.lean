import Mathlib

/-!
# Stage 866: Interest-free CFMM secondary share liquidity and Aumann attester consensus

Ported and adapted to Lean 4.35 from `PaperLib.Probability.Finance.MarketMaker` and
`PaperLib.Probability.Decision.AumannAgreement` (The PaperLib contributors, Apache 2.0 license),
with original ownership-pool and evidence-consensus bridges appended below. All proofs depend
strictly on `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Constant-Function / Constant-Product Market Makers (`AMMCore`)**: strictly antitone reserve
   curves, positive buy/sell exchange rates, adjacent-tick buy/sell duality, and exact CPMM
   marginal/buy/sell prices — providing interest-free, zero-borrowing secondary share liquidity.
2. **Aumann's Agreement Theorem (`AumannCore`)**: common-prior agents with common knowledge of
   their posteriors must assign identical probabilities (`aumann_agreement`), paired with the sharp
   counterexample showing disagreement persists without common knowledge.
3. **Secondary Liquidity & Attester Consensus Bridge (`LiquidityConsensusBridge`)**:
   - `interest_free_cpmm_price_duality`: combines strict positivity of CPMM buy/sell exchange
     rates with exact adjacent-tick buy/sell symmetry on any constant-product reserve grid.
   - `attester_common_knowledge_consensus_and_limit`: applies Aumann's theorem to common-prior
     evidence attesters (extending Stage 855) together with the sharp no-common-knowledge limit.
-/

namespace OwnershipAMMAndConsensus

namespace AMMCore
/-!
# Constant-Function Market Makers, Reserve Grids, and Order-Statistics Dispersion

This module develops a foundational mathematical framework for two-asset constant-function market
makers (CFMMs), finite reserve grids, discrete and marginal exchange rates, fee-adjusted slippage
decompositions, constant-product market maker (CPMM) instantiations, and bivariate order-statistics
dispersion under location-scale families.

## Main declarations

- `ProbabilityTheory.ConstantFunctionMarketMaker`, `ProbabilityTheory.IsCFMM`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.levelFun_strictAntiOn`: two-asset CFMM
  interface (`tradingFun`, `depth`, `levelFun`) and strict antitonicity of the level curve on
  `(0, ∞)`.
- `ProbabilityTheory.ReserveGrid`, `ProbabilityTheory.IsReserveGrid`,
  `ProbabilityTheory.ReserveGrid.pos`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.reserveX_strictAnti`: strictly increasing positive
  risky-asset reserve grids and induced strictly decreasing numéraire reserves.
- `ProbabilityTheory.ReserveGrid.stepDelta`, `ProbabilityTheory.ReserveGrid.stepDelta_pos`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`,
  `ProbabilityTheory.ReserveGrid.buyDeltaAt`, `ProbabilityTheory.ReserveGrid.sellDeltaAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate_lt_marginalRate_lt_buyRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.tendsto_buySlope_zero`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.tendsto_sellSlope_zero`: discrete grid quotes,
  adjacency identity, strict convexity bid--mid--ask ordering, and infinitesimal spread limits.
- `ProbabilityTheory.feeBuyRate`, `ProbabilityTheory.feeSellRate`,
  `ProbabilityTheory.buySlippage_eq_convexity_add_fee`,
  `ProbabilityTheory.sellSlippage_eq_convexity_add_fee`: fee-adjusted quotes and additive
  convexity-plus-fee slippage decompositions.
- `ProbabilityTheory.cpmmMarketMaker`, `ProbabilityTheory.isCFMM_cpmmMarketMaker`,
  `ProbabilityTheory.strictConvexOn_cpmmMarketMaker`,
  `ProbabilityTheory.marginalRate_cpmmMarketMaker`, `ProbabilityTheory.cpmmPriceGrid`,
  `ProbabilityTheory.isReserveGrid_cpmmPriceGrid`, `ProbabilityTheory.marginalRate_cpmmPriceGrid`,
  `ProbabilityTheory.buyRate_cpmmPriceGrid`: constant-product market maker (`x * y = p ^ 2`),
  constant-price-step reserve grid, and geometric-mean discrete execution rates.
- `ProbabilityTheory.integral_min_locationScale`, `ProbabilityTheory.integral_max_locationScale`,
  `ProbabilityTheory.strictAntiOn_integral_min_locationScale`,
  `ProbabilityTheory.strictMonoOn_integral_max_locationScale`,
  `ProbabilityTheory.exists_iid_twoPoint_variance_lt_and_integral_min_lt`: location-scale
  bivariate minimum and maximum expectation formulas, strict scale monotonicity, and a `Bool × Bool`
  product-PMF witness separating variance ordering from expected-minimum ordering across general
  i.i.d. zero-mean laws.
-/



noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal


/-! ### 1. Constant-Function Market Makers -/

section CFMM

/-- A two-asset constant-function market maker (CFMM) exchanging a numéraire reserve (`x`) and a
risky-asset reserve (`y`), specified by its invariant trading function `tradingFun x y`, target
invariant depth `depth`, and level-curve map `levelFun y` expressing the numéraire reserve as a
function of the risky reserve. -/
@[ext]
structure ConstantFunctionMarketMaker where
  /-- Trading invariant function `(x, y) ↦ f(x, y)` of numéraire and risky reserves. -/
  tradingFun : ℝ → ℝ → ℝ
  /-- Target invariant level `p ^ 2` of the pool. -/
  depth : ℝ
  /-- Level-curve map `y ↦ φ(y)` giving the numéraire reserve as a function of risky reserve `y`. -/
  levelFun : ℝ → ℝ

/-- Typeclass asserting that a `ConstantFunctionMarketMaker` has positive depth, positive
numéraire reserves on `(0, ∞)`, satisfies `tradingFun (levelFun y) y = depth` for all `y > 0`,
and has strictly increasing `tradingFun` in each reserve coordinate on `(0, ∞)`. -/
class IsCFMM (M : ConstantFunctionMarketMaker) : Prop where
  depth_pos : 0 < M.depth
  levelFun_pos : ∀ {y : ℝ}, 0 < y → 0 < M.levelFun y
  tradingFun_levelFun : ∀ {y : ℝ}, 0 < y → M.tradingFun (M.levelFun y) y = M.depth
  tradingFun_strictMono_left :
    ∀ {y : ℝ}, 0 < y → StrictMonoOn (fun x ↦ M.tradingFun x y) (Set.Ioi 0)
  tradingFun_strictMono_right :
    ∀ {x : ℝ}, 0 < x → StrictMonoOn (fun y ↦ M.tradingFun x y) (Set.Ioi 0)

/-- For any CFMM `M`, the level-curve map `M.levelFun` is strictly antitone on `(0, ∞)`. -/
theorem ConstantFunctionMarketMaker.levelFun_strictAntiOn
    (M : ConstantFunctionMarketMaker) [IsCFMM M] :
    StrictAntiOn M.levelFun (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hlt
  push Not at hlt
  have hx₁ : M.levelFun y₁ ∈ Set.Ioi 0 := IsCFMM.levelFun_pos hy₁
  have hx₂ : M.levelFun y₂ ∈ Set.Ioi 0 := IsCFMM.levelFun_pos hy₂
  have h₁ : M.tradingFun (M.levelFun y₁) y₁ ≤ M.tradingFun (M.levelFun y₂) y₁ :=
    (IsCFMM.tradingFun_strictMono_left hy₁).monotoneOn hx₁ hx₂ hlt
  have h₂ : M.tradingFun (M.levelFun y₂) y₁ < M.tradingFun (M.levelFun y₂) y₂ :=
    IsCFMM.tradingFun_strictMono_right hx₂ hy₁ hy₂ hy
  have hlt_depth := lt_of_le_of_lt h₁ h₂
  rw [IsCFMM.tradingFun_levelFun hy₁, IsCFMM.tradingFun_levelFun hy₂] at hlt_depth
  exact lt_irrefl M.depth hlt_depth

end CFMM

/-! ### 2. Finite Reserve Grids -/

section ReserveGrids

/-- A finite grid of `2 * halfLen + 1` risky-asset reserve levels `y₀, y₁, …, y_{2N}`. -/
@[ext]
structure ReserveGrid where
  /-- Half-length `N` of the symmetric `2 * N + 1` grid index set. -/
  halfLen : ℕ
  /-- Monotone map `k ↦ y_k` assigning risky-asset reserve levels to grid indices. -/
  grid : Fin (2 * halfLen + 1) → ℝ

/-- Typeclass asserting that `G : ReserveGrid` starts strictly above zero (`0 < G.grid 0`) and
is strictly increasing along `Fin (2 * G.halfLen + 1)`. -/
class IsReserveGrid (G : ReserveGrid) : Prop where
  zero_lt_base : 0 < G.grid 0
  strictMono_grid : StrictMono G.grid

/-- Every reserve level `G.grid j` on a valid reserve grid `G` is strictly positive. -/
theorem ReserveGrid.pos (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen + 1)) : 0 < G.grid j :=
  lt_of_lt_of_le IsReserveGrid.zero_lt_base
    (IsReserveGrid.strictMono_grid.monotone (Fin.zero_le j))

/-- Along a valid reserve grid `G`, the numéraire reserves `j ↦ M.levelFun (G.grid j)` of any
CFMM `M` are strictly antitone. -/
theorem ConstantFunctionMarketMaker.reserveX_strictAnti
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] :
    StrictAnti (fun j ↦ M.levelFun (G.grid j)) :=
  fun i j hij ↦ M.levelFun_strictAntiOn (G.pos i) (G.pos j)
    (IsReserveGrid.strictMono_grid hij)

end ReserveGrids

/-! ### 3. Discrete & Marginal Exchange Rates -/

section ExchangeRates

/-- Risky-asset step size `G.grid j.succ - G.grid j.castSucc` across interval `j` of `G`. -/
def ReserveGrid.stepDelta (G : ReserveGrid) (j : Fin (2 * G.halfLen)) : ℝ :=
  G.grid j.succ - G.grid j.castSucc

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.stepDelta`. -/
lemma ReserveGrid.stepDelta_def (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.stepDelta j = G.grid j.succ - G.grid j.castSucc :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.stepDelta`. -/
@[simp, grind =]
lemma ReserveGrid.stepDelta_apply (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.stepDelta j = G.grid j.succ - G.grid j.castSucc :=
  rfl

/-- Every step size `G.stepDelta j` on a valid reserve grid `G` is strictly positive. -/
theorem ReserveGrid.stepDelta_pos (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen)) : 0 < G.stepDelta j := by
  rw [stepDelta_apply, sub_pos]
  exact IsReserveGrid.strictMono_grid j.castSucc_lt_succ

/-- Marginal exchange rate `-deriv M.levelFun y` (numéraire per unit of risky asset) at risky
reserve level `y`. -/
def ConstantFunctionMarketMaker.marginalRate (M : ConstantFunctionMarketMaker) (y : ℝ) : ℝ :=
  -deriv M.levelFun y

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`. -/
lemma ConstantFunctionMarketMaker.marginalRate_def (M : ConstantFunctionMarketMaker) (y : ℝ) :
    M.marginalRate y = -deriv M.levelFun y :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.marginalRate_apply (M : ConstantFunctionMarketMaker) (y : ℝ) :
    M.marginalRate y = -deriv M.levelFun y :=
  rfl

/-- Effective exchange rate for buying `G.stepDelta j` units of risky asset starting from
`G.grid j.succ` down to `G.grid j.castSucc`. -/
def ConstantFunctionMarketMaker.buyRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) : ℝ :=
  (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`. -/
lemma ConstantFunctionMarketMaker.buyRate_def (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.buyRate_apply (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Effective exchange rate for selling `G.stepDelta j` units of risky asset starting from
`G.grid j.castSucc` up to `G.grid j.succ`. -/
def ConstantFunctionMarketMaker.sellRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) : ℝ :=
  (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`. -/
lemma ConstantFunctionMarketMaker.sellRate_def (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.sellRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.sellRate_apply (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.sellRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Across the same grid interval `j`, the buy rate from `j.succ` to `j.castSucc` equals the sell
rate from `j.castSucc` to `j.succ`. -/
lemma ConstantFunctionMarketMaker.buyRate_eq_sellRate (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRate G j = M.sellRate G j :=
  rfl

/-- Every discrete buy rate on a valid CFMM and reserve grid is strictly positive. -/
theorem ConstantFunctionMarketMaker.buyRate_pos (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] (j : Fin (2 * G.halfLen)) :
    0 < M.buyRate G j := by
  rw [buyRate_apply]
  exact div_pos (sub_pos.mpr (M.reserveX_strictAnti G j.castSucc_lt_succ))
    (G.stepDelta_pos j)

/-- Every discrete sell rate on a valid CFMM and reserve grid is strictly positive. -/
theorem ConstantFunctionMarketMaker.sellRate_pos (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] (j : Fin (2 * G.halfLen)) :
    0 < M.sellRate G j :=
  M.buyRate_pos G j

/-- Grid-point indexed buy rate at grid node `k`, stepping down to `k - 1` when `0 < k.val` and
defaulting to `0` at `k = 0`. -/
def ConstantFunctionMarketMaker.buyRateAt (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_def (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.buyRateAt G k =
      if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.buyRateAt_apply (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.buyRateAt G k =
      if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Grid-point indexed sell rate at grid node `k`, stepping up to `k + 1` when
`k.val < 2 * G.halfLen` and defaulting to `0` at `k = 2 * G.halfLen`. -/
def ConstantFunctionMarketMaker.sellRateAt (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_def (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.sellRateAt G k = if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.sellRateAt_apply (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.sellRateAt G k = if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0 :=
  rfl

/-- Grid-point indexed risky-asset buy step size at node `k`, equal to `G.stepDelta (k - 1)` when
`0 < k.val` and `0` at `k = 0`. -/
def ReserveGrid.buyDeltaAt (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.buyDeltaAt`. -/
lemma ReserveGrid.buyDeltaAt_def (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.buyDeltaAt k =
      if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.buyDeltaAt`. -/
@[simp, grind =]
lemma ReserveGrid.buyDeltaAt_apply (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.buyDeltaAt k =
      if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Grid-point indexed risky-asset sell step size at node `k`, equal to `G.stepDelta k` when
`k.val < 2 * G.halfLen` and `0` at `k = 2 * G.halfLen`. -/
def ReserveGrid.sellDeltaAt (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.sellDeltaAt`. -/
lemma ReserveGrid.sellDeltaAt_def (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.sellDeltaAt k = if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.sellDeltaAt`. -/
@[simp, grind =]
lemma ReserveGrid.sellDeltaAt_apply (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.sellDeltaAt k = if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0 :=
  rfl

/-- At successor index `j.succ`, `M.buyRateAt G j.succ` evaluates to `M.buyRate G j`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_succ (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRateAt G j.succ = M.buyRate G j := by
  rw [buyRateAt_apply]
  split_ifs with h
  · have hij : (⟨j.succ.val - 1, by omega⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Nat.succ_sub_one j.val)
    rw [hij]
  · exact False.elim (h (Nat.succ_pos j.val))

/-- At boundary index `0`, `M.buyRateAt G 0` evaluates to `0`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_zero (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) :
    M.buyRateAt G 0 = 0 := by
  rw [buyRateAt_apply]
  simp

/-- At embedded index `j.castSucc`, `M.sellRateAt G j.castSucc` evaluates to `M.sellRate G j`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_castSucc (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.sellRateAt G j.castSucc = M.sellRate G j := by
  rw [sellRateAt_apply]
  split_ifs with h
  · have hij : (⟨j.castSucc.val, h⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Fin.val_castSucc j)
    rw [hij]
  · simp [Fin.val_castSucc] at h

/-- At upper boundary index `2 * G.halfLen`, `M.sellRateAt G` evaluates to `0`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_last (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) :
    M.sellRateAt G ⟨2 * G.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [sellRateAt_apply]
  simp

/-- At successor index `j.succ`, `G.buyDeltaAt j.succ` evaluates to `G.stepDelta j`. -/
lemma ReserveGrid.buyDeltaAt_succ (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.buyDeltaAt j.succ = G.stepDelta j := by
  rw [buyDeltaAt_apply]
  split_ifs with h
  · have hij : (⟨j.succ.val - 1, by omega⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Nat.succ_sub_one j.val)
    rw [hij]
  · exact False.elim (h (Nat.succ_pos j.val))

/-- At boundary index `0`, `G.buyDeltaAt 0` evaluates to `0`. -/
lemma ReserveGrid.buyDeltaAt_zero (G : ReserveGrid) :
    G.buyDeltaAt 0 = 0 := by
  rw [buyDeltaAt_apply]
  simp

/-- At embedded index `j.castSucc`, `G.sellDeltaAt j.castSucc` evaluates to `G.stepDelta j`. -/
lemma ReserveGrid.sellDeltaAt_castSucc (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.sellDeltaAt j.castSucc = G.stepDelta j := by
  rw [sellDeltaAt_apply]
  split_ifs with h
  · have hij : (⟨j.castSucc.val, h⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Fin.val_castSucc j)
    rw [hij]
  · simp [Fin.val_castSucc] at h

/-- At upper boundary index `2 * G.halfLen`, `G.sellDeltaAt` evaluates to `0`. -/
lemma ReserveGrid.sellDeltaAt_last (G : ReserveGrid) :
    G.sellDeltaAt ⟨2 * G.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [sellDeltaAt_apply]
  simp

/-- Quote adjacency identity: the buy rate at `j.succ` equals the sell rate at `j.castSucc`. -/
theorem ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRateAt G j.succ = M.sellRateAt G j.castSucc := by
  rw [buyRateAt_succ, sellRateAt_castSucc, buyRate_eq_sellRate]

/-- Step-size adjacency identity: `G.buyDeltaAt j.succ = G.sellDeltaAt j.castSucc`. -/
theorem ReserveGrid.buyDeltaAt_succ_eq_sellDeltaAt
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.buyDeltaAt j.succ = G.sellDeltaAt j.castSucc := by
  rw [buyDeltaAt_succ, sellDeltaAt_castSucc]

/-- Numéraire expenditure identity across grid interval `j`:
`M.buyRate G j * G.stepDelta j = M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)`. -/
theorem ConstantFunctionMarketMaker.buyRate_mul_stepDelta
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j * G.stepDelta j =
      M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ) := by
  rw [buyRate_apply, div_mul_cancel₀ _ (G.stepDelta_pos j).ne']

private lemma neg_slope_eq_sellRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    -slope M.levelFun (G.grid j.castSucc) (G.grid j.succ) = M.sellRate G j := by
  rw [slope_def_field, ConstantFunctionMarketMaker.sellRate_apply, ReserveGrid.stepDelta_apply]
  ring

private lemma neg_slope_eq_buyRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    -slope M.levelFun (G.grid j.castSucc) (G.grid j.succ) = M.buyRate G j := by
  rw [neg_slope_eq_sellRate, ConstantFunctionMarketMaker.buyRate_eq_sellRate]

/-- Strict convexity bid--mid--ask ordering on a valid reserve grid: if `M.levelFun` is strictly
convex and differentiable on `(0, ∞)`, then across every grid interval `j`, the discrete sell rate
is strictly below the left-endpoint marginal rate and the right-endpoint marginal rate is strictly
below the discrete buy rate. -/
theorem ConstantFunctionMarketMaker.sellRate_lt_marginalRate_lt_buyRate
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) M.levelFun)
    (hdiff : DifferentiableOn ℝ M.levelFun (Set.Ioi 0)) :
    (∀ j : Fin (2 * G.halfLen), 0 < j.val →
      M.sellRate G j < M.marginalRate (G.grid j.castSucc)) ∧
    (∀ j : Fin (2 * G.halfLen),
      M.marginalRate (G.grid j.succ) < M.buyRate G j) := by
  refine ⟨fun j _ ↦ ?_, fun j ↦ ?_⟩
  · have hy₀ : G.grid j.castSucc ∈ Set.Ioi 0 := G.pos j.castSucc
    have hy₁ : G.grid j.succ ∈ Set.Ioi 0 := G.pos j.succ
    have hlt : G.grid j.castSucc < G.grid j.succ :=
      IsReserveGrid.strictMono_grid j.castSucc_lt_succ
    have hd₀ : DifferentiableAt ℝ M.levelFun (G.grid j.castSucc) :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hy₀)
    have hslope := neg_lt_neg (hconv.deriv_lt_slope hy₀ hy₁ hlt hd₀)
    rwa [neg_slope_eq_sellRate, ← marginalRate_apply] at hslope
  · have hy₀ : G.grid j.castSucc ∈ Set.Ioi 0 := G.pos j.castSucc
    have hy₁ : G.grid j.succ ∈ Set.Ioi 0 := G.pos j.succ
    have hlt : G.grid j.castSucc < G.grid j.succ :=
      IsReserveGrid.strictMono_grid j.castSucc_lt_succ
    have hd₁ : DifferentiableAt ℝ M.levelFun (G.grid j.succ) :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hy₁)
    have hslope := neg_lt_neg (hconv.slope_lt_deriv hy₀ hy₁ hlt hd₁)
    rwa [neg_slope_eq_buyRate, ← marginalRate_apply] at hslope

/-- Strict bid--mid--ask spread ordering at every interior grid node `k` (`0 < k.val` and
`k.val < 2 * G.halfLen`): `M.sellRateAt G k < M.marginalRate (G.grid k) < M.buyRateAt G k`. -/
theorem ConstantFunctionMarketMaker.sellRateAt_lt_marginalRate_lt_buyRateAt
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) M.levelFun)
    (hdiff : DifferentiableOn ℝ M.levelFun (Set.Ioi 0))
    {k : Fin (2 * G.halfLen + 1)} (hk₀ : 0 < k.val) (hk₁ : k.val < 2 * G.halfLen) :
    M.sellRateAt G k < M.marginalRate (G.grid k) ∧
      M.marginalRate (G.grid k) < M.buyRateAt G k := by
  refine ⟨?_, ?_⟩
  · let j : Fin (2 * G.halfLen) := ⟨k.val, hk₁⟩
    have hjk : j.castSucc = k := Fin.ext (Fin.val_castSucc j)
    have hsell := (M.sellRate_lt_marginalRate_lt_buyRate G hconv hdiff).1 j hk₀
    rwa [← M.sellRateAt_castSucc G j, hjk] at hsell
  · let j : Fin (2 * G.halfLen) := ⟨k.val - 1, by omega⟩
    have hjk : j.succ = k := Fin.ext (Nat.sub_add_cancel hk₀)
    have hbuy := (M.sellRate_lt_marginalRate_lt_buyRate G hconv hdiff).2 j
    rwa [← M.buyRateAt_succ G j, hjk] at hbuy

/-- Infinitesimal buy-slope limit: if `M.levelFun` has derivative `φ'` at `y₀`, then as `h → 0`
from above (`h ∈ Set.Ioi 0`), `(M.levelFun (y₀ - h) - M.levelFun y₀) / h → -φ'`. -/
theorem ConstantFunctionMarketMaker.tendsto_buySlope_zero
    (M : ConstantFunctionMarketMaker) {φ' y₀ : ℝ}
    (hderiv : HasDerivAt M.levelFun φ' y₀) :
    Tendsto (fun h : ℝ ↦ (M.levelFun (y₀ - h) - M.levelFun y₀) / h)
      (𝓝[>] 0) (𝓝 (-φ')) := by
  have h0 : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact neg_lt_zero.mpr hh
  have hlim := (hderiv.tendsto_slope_zero_left.comp hneg).neg
  refine hlim.congr fun h ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul]
  rw [inv_mul_eq_div, div_neg, neg_neg, ← sub_eq_add_neg, sub_eq_add_neg y₀ h]

/-- Infinitesimal sell-slope limit: if `M.levelFun` has derivative `φ'` at `y₀`, then as `h → 0`
from above (`h ∈ Set.Ioi 0`), `(M.levelFun y₀ - M.levelFun (y₀ + h)) / h → -φ'`. -/
theorem ConstantFunctionMarketMaker.tendsto_sellSlope_zero
    (M : ConstantFunctionMarketMaker) {φ' y₀ : ℝ}
    (hderiv : HasDerivAt M.levelFun φ' y₀) :
    Tendsto (fun h : ℝ ↦ (M.levelFun y₀ - M.levelFun (y₀ + h)) / h)
      (𝓝[>] 0) (𝓝 (-φ')) := by
  have hlim := hderiv.tendsto_slope_zero_right.neg
  refine hlim.congr fun h ↦ ?_
  simp only [smul_eq_mul]
  rw [inv_mul_eq_div, ← neg_div, neg_sub]

end ExchangeRates

/-! ### 4. Fee-Adjusted Quotes & Slippage Decomposition -/

section FeesAndSlippage

/-- Fee-adjusted buy execution rate `(1 + m) * Zminus` for gross buy rate `Zminus` and
proportional fee `m`. -/
def feeBuyRate (Zminus m : ℝ) : ℝ := (1 + m) * Zminus

/-- Unfolding formula for `ProbabilityTheory.feeBuyRate`. -/
lemma feeBuyRate_def (Zminus m : ℝ) : feeBuyRate Zminus m = (1 + m) * Zminus := rfl

/-- Evaluation formula for `ProbabilityTheory.feeBuyRate`. -/
@[simp, grind =]
lemma feeBuyRate_apply (Zminus m : ℝ) : feeBuyRate Zminus m = (1 + m) * Zminus := rfl

/-- Fee-adjusted sell execution rate `(1 - p) * Zplus` for gross sell rate `Zplus` and
proportional fee `p`. -/
def feeSellRate (Zplus p : ℝ) : ℝ := (1 - p) * Zplus

/-- Unfolding formula for `ProbabilityTheory.feeSellRate`. -/
lemma feeSellRate_def (Zplus p : ℝ) : feeSellRate Zplus p = (1 - p) * Zplus := rfl

/-- Evaluation formula for `ProbabilityTheory.feeSellRate`. -/
@[simp, grind =]
lemma feeSellRate_apply (Zplus p : ℝ) : feeSellRate Zplus p = (1 - p) * Zplus := rfl

/-- Additive decomposition of total buy slippage `(feeBuyRate Zminus m - Z) * Δ` into convexity
impact `(Zminus - Z) * Δ` plus proportional fee `m * Zminus * Δ`. -/
theorem buySlippage_eq_convexity_add_fee (Z Zminus m Δ : ℝ) :
    (feeBuyRate Zminus m - Z) * Δ = (Zminus - Z) * Δ + m * Zminus * Δ := by
  rw [feeBuyRate_apply]
  ring

/-- Additive decomposition of total sell slippage `(Z - feeSellRate Zplus p) * Δ` into convexity
impact `(Z - Zplus) * Δ` plus proportional fee `p * Zplus * Δ`. -/
theorem sellSlippage_eq_convexity_add_fee (Z Zplus p Δ : ℝ) :
    (Z - feeSellRate Zplus p) * Δ = (Z - Zplus) * Δ + p * Zplus * Δ := by
  rw [feeSellRate_apply]
  ring

end FeesAndSlippage

/-! ### 5. Constant-Product Market Maker (CPMM) & Constant-Price-Step Grid -/

section CPMM

/-- Constant-product market maker (`x * y = p ^ 2`) with level curve `y ↦ p ^ 2 / y`. -/
def cpmmMarketMaker (p : ℝ) : ConstantFunctionMarketMaker :=
  ⟨fun x y ↦ x * y, p ^ 2, fun y ↦ p ^ 2 / y⟩

/-- Unfolding formula for `ProbabilityTheory.cpmmMarketMaker`. -/
lemma cpmmMarketMaker_def (p : ℝ) :
    cpmmMarketMaker p = ⟨fun x y ↦ x * y, p ^ 2, fun y ↦ p ^ 2 / y⟩ :=
  rfl

/-- Trading function of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_tradingFun (p x y : ℝ) :
    (cpmmMarketMaker p).tradingFun x y = x * y :=
  rfl

/-- Invariant depth of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_depth (p : ℝ) :
    (cpmmMarketMaker p).depth = p ^ 2 :=
  rfl

/-- Level-curve function of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_levelFun (p y : ℝ) :
    (cpmmMarketMaker p).levelFun y = p ^ 2 / y :=
  rfl

/-- For every `p > 0`, `cpmmMarketMaker p` satisfies `IsCFMM`. -/
theorem isCFMM_cpmmMarketMaker {p : ℝ} (hp : 0 < p) : IsCFMM (cpmmMarketMaker p) where
  depth_pos := sq_pos_of_pos hp
  levelFun_pos := fun hy ↦ div_pos (sq_pos_of_pos hp) hy
  tradingFun_levelFun := fun hy ↦ div_mul_cancel₀ (p ^ 2) hy.ne'
  tradingFun_strictMono_left := fun hy _ _ _ _ hx ↦ mul_lt_mul_of_pos_right hx hy
  tradingFun_strictMono_right := fun hx _ _ _ _ hy ↦ mul_lt_mul_of_pos_left hy hx

/-- For every `p > 0`, the level curve `y ↦ p ^ 2 / y` of `cpmmMarketMaker p` is strictly convex
on `(0, ∞)`. -/
theorem strictConvexOn_cpmmMarketMaker {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ioi 0) (cpmmMarketMaker p).levelFun := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hden : 0 < x * y * (a * x + (1 - a) * y) := by positivity
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnum : 0 < p ^ 2 * a * (1 - a) * (x - y) ^ 2 := by positivity
  have hdiff : a * (cpmmMarketMaker p).levelFun x + (1 - a) * (cpmmMarketMaker p).levelFun y -
      (cpmmMarketMaker p).levelFun (a * x + (1 - a) * y) =
      (p ^ 2 * a * (1 - a) * (x - y) ^ 2) / (x * y * (a * x + (1 - a) * y)) := by
    simp only [cpmmMarketMaker_levelFun]
    field_simp
    ring
  simp only [smul_eq_mul]
  rw [← sub_pos, hdiff]
  exact div_pos hnum hden

/-- For every `p : ℝ`, the level curve of `cpmmMarketMaker p` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_cpmmMarketMaker (p : ℝ) :
    DifferentiableOn ℝ (cpmmMarketMaker p).levelFun (Set.Ioi 0) := by
  intro y hy
  have hfun : (cpmmMarketMaker p).levelFun = fun t : ℝ ↦ p ^ 2 * t⁻¹ := by
    ext t
    rw [cpmmMarketMaker_levelFun, div_eq_mul_inv]
  rw [hfun]
  exact ((hasDerivAt_inv (ne_of_gt hy)).const_mul (p ^ 2)).differentiableAt.differentiableWithinAt

/-- At any nonzero risky reserve `y ≠ 0`, the marginal rate of `cpmmMarketMaker p` is
`p ^ 2 / y ^ 2`. -/
theorem marginalRate_cpmmMarketMaker {p y : ℝ} (hy : y ≠ 0) :
    (cpmmMarketMaker p).marginalRate y = p ^ 2 / y ^ 2 := by
  rw [ConstantFunctionMarketMaker.marginalRate_apply]
  have hfun : (cpmmMarketMaker p).levelFun = fun t : ℝ ↦ p ^ 2 * t⁻¹ := by
    ext t
    rw [cpmmMarketMaker_levelFun, div_eq_mul_inv]
  have hderiv : HasDerivAt (fun t : ℝ ↦ p ^ 2 * t⁻¹) (p ^ 2 * (-(y ^ 2)⁻¹)) y :=
    (hasDerivAt_inv hy).const_mul (p ^ 2)
  rw [hfun, hderiv.deriv]
  ring

/-- Constant-price-step reserve grid for `cpmmMarketMaker p` centered at price `z₀` with step
`δ` and half-length `N`, whose `j`-th risky reserve is `√(p ^ 2 / (z₀ - δ * (j - N)))`. -/
def cpmmPriceGrid (p z₀ δ : ℝ) (N : ℕ) : ReserveGrid :=
  ⟨N, fun j ↦ Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)))⟩

/-- Unfolding formula for `ProbabilityTheory.cpmmPriceGrid`. -/
lemma cpmmPriceGrid_def (p z₀ δ : ℝ) (N : ℕ) :
    cpmmPriceGrid p z₀ δ N =
      ⟨N, fun j ↦ Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)))⟩ :=
  rfl

/-- Half-length of `ProbabilityTheory.cpmmPriceGrid`. -/
@[simp, grind =]
lemma cpmmPriceGrid_halfLen (p z₀ δ : ℝ) (N : ℕ) :
    (cpmmPriceGrid p z₀ δ N).halfLen = N :=
  rfl

/-- Grid evaluation of `ProbabilityTheory.cpmmPriceGrid`. -/
@[simp, grind =]
lemma cpmmPriceGrid_grid (p z₀ δ : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    (cpmmPriceGrid p z₀ δ N).grid j = Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N))) :=
  rfl

private lemma cpmmPriceGrid_denom_pos {z₀ δ : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hz : 0 < z₀ - δ * N) (k : Fin (2 * N + 1)) :
    0 < z₀ - δ * ((k.val : ℝ) - N) := by
  have hk_le : (k.val : ℝ) ≤ 2 * N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hsub_le : (k.val : ℝ) - N ≤ N := by linarith
  have hmul_le : δ * ((k.val : ℝ) - N) ≤ δ * N := mul_le_mul_of_nonneg_left hsub_le hδ.le
  linarith

/-- Whenever `0 < p`, `0 < δ`, and `0 < z₀ - δ * N`, `cpmmPriceGrid p z₀ δ N` is a valid
reserve grid (`IsReserveGrid`). -/
theorem isReserveGrid_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) :
    IsReserveGrid (cpmmPriceGrid p z₀ δ N) where
  zero_lt_base := by
    dsimp only [cpmmPriceGrid]
    exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hp) (cpmmPriceGrid_denom_pos hδ hz 0))
  strictMono_grid := by
    intro i j hij
    dsimp only [cpmmPriceGrid] at i j ⊢
    have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hZ_lt : z₀ - δ * ((j.val : ℝ) - N) < z₀ - δ * ((i.val : ℝ) - N) := by
      nlinarith
    have hZj_pos : 0 < z₀ - δ * ((j.val : ℝ) - N) := cpmmPriceGrid_denom_pos hδ hz j
    have hdiv_lt : p ^ 2 / (z₀ - δ * ((i.val : ℝ) - N)) <
        p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hp) hZj_pos hZ_lt
    exact Real.sqrt_lt_sqrt (div_pos (sq_pos_of_pos hp)
      (cpmmPriceGrid_denom_pos hδ hz i)).le hdiv_lt

/-- At grid node `k`, the marginal exchange rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals `z₀ - δ * ((k.val : ℝ) - N)`. -/
theorem marginalRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (k : Fin (2 * N + 1)) :
    (cpmmMarketMaker p).marginalRate ((cpmmPriceGrid p z₀ δ N).grid k) =
      z₀ - δ * ((k.val : ℝ) - N) := by
  have hZ : 0 < z₀ - δ * ((k.val : ℝ) - N) := cpmmPriceGrid_denom_pos hδ hz k
  have hq : 0 < p ^ 2 / (z₀ - δ * ((k.val : ℝ) - N)) := div_pos (sq_pos_of_pos hp) hZ
  have hy_ne : (cpmmPriceGrid p z₀ δ N).grid k ≠ 0 := by
    rw [cpmmPriceGrid_grid]
    exact (Real.sqrt_pos.mpr hq).ne'
  rw [marginalRate_cpmmMarketMaker hy_ne, cpmmPriceGrid_grid, Real.sq_sqrt hq.le,
    div_div_cancel₀ (sq_pos_of_pos hp).ne']

/-- Across grid interval `j`, the discrete buy rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals the geometric mean `√(Z_j * Z_{j+1})` of the endpoint marginal
prices `Z_j = z₀ - δ * (j - N)` and `Z_{j+1} = z₀ - δ * (j + 1 - N)`. -/
theorem buyRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (j : Fin (2 * N)) :
    (cpmmMarketMaker p).buyRate (cpmmPriceGrid p z₀ δ N) j =
      Real.sqrt ((z₀ - δ * ((j.val : ℝ) - N)) * (z₀ - δ * ((j.val : ℝ) + 1 - N))) := by
  set Z₀ : ℝ := z₀ - δ * ((j.val : ℝ) - N)
  set Z₁ : ℝ := z₀ - δ * ((j.val : ℝ) + 1 - N)
  have hZ₁_pos : 0 < Z₁ := by
    have h := cpmmPriceGrid_denom_pos hδ hz ⟨j.val + 1, by omega⟩
    simpa [Z₁, Nat.cast_add, Nat.cast_one] using h
  have hZ₁_lt_Z₀ : Z₁ < Z₀ := by
    dsimp only [Z₀, Z₁]
    linarith
  have hZ₀_pos : 0 < Z₀ := lt_trans hZ₁_pos hZ₁_lt_Z₀
  set s₀ : ℝ := Real.sqrt Z₀
  set s₁ : ℝ := Real.sqrt Z₁
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hZ₁_pos
  have hs₁_lt_s₀ : s₁ < s₀ := Real.sqrt_lt_sqrt hZ₁_pos.le hZ₁_lt_Z₀
  have hs₀_pos : 0 < s₀ := lt_trans hs₁_pos hs₁_lt_s₀
  have hdiff_ne : s₀ - s₁ ≠ 0 := sub_ne_zero.mpr hs₁_lt_s₀.ne'
  dsimp only [cpmmPriceGrid]
  rw [ConstantFunctionMarketMaker.buyRate_apply, ReserveGrid.stepDelta_apply,
    cpmmMarketMaker_levelFun, cpmmMarketMaker_levelFun]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hr₀ : Real.sqrt (p ^ 2 / Z₀) = p / s₀ := by
    rw [Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.le]
  have hr₁ : Real.sqrt (p ^ 2 / Z₁) = p / s₁ := by
    rw [Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.le]
  change (p ^ 2 / Real.sqrt (p ^ 2 / Z₀) - p ^ 2 / Real.sqrt (p ^ 2 / Z₁)) /
      (Real.sqrt (p ^ 2 / Z₁) - Real.sqrt (p ^ 2 / Z₀)) = Real.sqrt (Z₀ * Z₁)
  rw [hr₀, hr₁]
  have hval : (p ^ 2 / (p / s₀) - p ^ 2 / (p / s₁)) / (p / s₁ - p / s₀) = s₀ * s₁ := by
    have hp_ne : p ≠ 0 := hp.ne'
    have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
    have hs₁_ne : s₁ ≠ 0 := hs₁_pos.ne'
    field_simp
  rw [hval, ← Real.sqrt_mul hZ₀_pos.le Z₁]

/-- Across grid interval `j`, the discrete sell rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals the geometric mean `√(Z_j * Z_{j+1})`. -/
theorem sellRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (j : Fin (2 * N)) :
    (cpmmMarketMaker p).sellRate (cpmmPriceGrid p z₀ δ N) j =
      Real.sqrt ((z₀ - δ * ((j.val : ℝ) - N)) * (z₀ - δ * ((j.val : ℝ) + 1 - N))) := by
  dsimp only [cpmmPriceGrid]
  have hbuy := buyRate_cpmmPriceGrid hp hδ hz j
  dsimp only [cpmmPriceGrid] at hbuy
  simpa [ConstantFunctionMarketMaker.sellRate_apply, ConstantFunctionMarketMaker.buyRate_apply]
    using hbuy

end CPMM

/-! ### 6. Location-Scale Order-Statistics Dispersion & Variance Counterexample -/

section LocationScaleOrderStats

private lemma min_locationScale_eq (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℝ) :
    min (μ + σ * a) (μ + σ * b) = μ + (σ / 2) * (a + b - |a - b|) := by
  rcases le_total a b with hab | hab
  · have hle : μ + σ * a ≤ μ + σ * b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hle : μ + σ * b ≤ μ + σ * a :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

private lemma max_locationScale_eq (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℝ) :
    max (μ + σ * a) (μ + σ * b) = μ + (σ / 2) * (a + b + |a - b|) := by
  rcases le_total a b with hab | hab
  · have hle : μ + σ * a ≤ μ + σ * b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hle : μ + σ * b ≤ μ + σ * a :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Expectation of the pairwise minimum under a common location-scale transformation
`(U₁, U₂) ↦ (μ + σ * U₁, μ + σ * U₂)` with `0 ≤ σ`:
`𝔼[min(μ + σ U₁, μ + σ U₂)] = μ + (σ / 2) * (𝔼[U₁] + 𝔼[U₂] - 𝔼[|U₁ - U₂|])`. -/
theorem integral_min_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P =
      μ + (σ / 2) * (∫ ω, U₁ ω ∂P + ∫ ω, U₂ ω ∂P - ∫ ω, |U₁ ω - U₂ ω| ∂P) := by
  have hpt : (fun ω ↦ min (μ + σ * U₁ ω) (μ + σ * U₂ ω)) =
      fun ω ↦ μ + (σ / 2) * (U₁ ω + U₂ ω - |U₁ ω - U₂ ω|) := by
    ext ω
    exact min_locationScale_eq μ hσ (U₁ ω) (U₂ ω)
  rw [hpt]
  have hint_add : Integrable (fun ω ↦ U₁ ω + U₂ ω) P := hU₁.add hU₂
  have hint_abs : Integrable (fun ω ↦ |U₁ ω - U₂ ω|) P := (hU₁.sub hU₂).abs
  have hint_diff : Integrable (fun ω ↦ U₁ ω + U₂ ω - |U₁ ω - U₂ ω|) P :=
    hint_add.sub hint_abs
  rw [integral_add (integrable_const μ) (hint_diff.const_mul (σ / 2)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_sub hint_add hint_abs, integral_add hU₁ hU₂]

/-- Expectation of the pairwise maximum under a common location-scale transformation
`(U₁, U₂) ↦ (μ + σ * U₁, μ + σ * U₂)` with `0 ≤ σ`:
`𝔼[max(μ + σ U₁, μ + σ U₂)] = μ + (σ / 2) * (𝔼[U₁] + 𝔼[U₂] + 𝔼[|U₁ - U₂|])`. -/
theorem integral_max_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P =
      μ + (σ / 2) * (∫ ω, U₁ ω ∂P + ∫ ω, U₂ ω ∂P + ∫ ω, |U₁ ω - U₂ ω| ∂P) := by
  have hpt : (fun ω ↦ max (μ + σ * U₁ ω) (μ + σ * U₂ ω)) =
      fun ω ↦ μ + (σ / 2) * (U₁ ω + U₂ ω + |U₁ ω - U₂ ω|) := by
    ext ω
    exact max_locationScale_eq μ hσ (U₁ ω) (U₂ ω)
  rw [hpt]
  have hint_add : Integrable (fun ω ↦ U₁ ω + U₂ ω) P := hU₁.add hU₂
  have hint_abs : Integrable (fun ω ↦ |U₁ ω - U₂ ω|) P := (hU₁.sub hU₂).abs
  have hint_sum : Integrable (fun ω ↦ U₁ ω + U₂ ω + |U₁ ω - U₂ ω|) P :=
    hint_add.add hint_abs
  rw [integral_add (integrable_const μ) (hint_sum.const_mul (σ / 2)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_add hint_add hint_abs, integral_add hU₁ hU₂]

/-- When `U₁, U₂` are integrable with `𝔼[U₁] = 0`, `𝔼[U₂] = 0`, and `0 < 𝔼[|U₁ - U₂|]`, the
expected minimum `σ ↦ 𝔼[min(μ + σ U₁, μ + σ U₂)]` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_integral_min_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0)
    (hdisp : 0 < ∫ ω, |U₁ ω - U₂ ω| ∂P) (μ : ℝ) :
    StrictAntiOn (fun σ : ℝ ↦ ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  rw [integral_min_locationScale P hU₁ hU₂ μ hσ₁,
    integral_min_locationScale P hU₁ hU₂ μ hσ₂, hmean₁, hmean₂]
  have hmul : (σ₁ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P < (σ₂ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P :=
    mul_lt_mul_of_pos_right (by linarith) hdisp
  linarith

/-- When `U₁, U₂` are integrable with `𝔼[U₁] = 0`, `𝔼[U₂] = 0`, and `0 < 𝔼[|U₁ - U₂|]`, the
expected maximum `σ ↦ 𝔼[max(μ + σ U₁, μ + σ U₂)]` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_integral_max_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0)
    (hdisp : 0 < ∫ ω, |U₁ ω - U₂ ω| ∂P) (μ : ℝ) :
    StrictMonoOn (fun σ : ℝ ↦ ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  rw [integral_max_locationScale P hU₁ hU₂ μ hσ₁,
    integral_max_locationScale P hU₁ hU₂ μ hσ₂, hmean₁, hmean₂]
  have hmul : (σ₁ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P < (σ₂ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P :=
    mul_lt_mul_of_pos_right (by linarith) hdisp
  linarith

/-- Two-point probability mass function on `Bool` assigning mass `q` to `true` and `1 - q` to
`false`, for `0 ≤ q ≤ 1`. -/
def twoPointPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Unfolding formula for `ProbabilityTheory.twoPointPMF`. -/
lemma twoPointPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    twoPointPMF q hq0 hq1 =
      PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.twoPointPMF`. -/
@[simp, grind =]
lemma twoPointPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    twoPointPMF q hq0 hq1 b = if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by
  rw [twoPointPMF_def, PMF.ofFintype_apply]

private lemma sum_bool_pmf (p : PMF Bool) : ∑ b : Bool, p b = 1 :=
  (tsum_fintype (fun b : Bool ↦ p b)).symm.trans p.tsum_coe

/-- Independent product probability mass function `p ⊗ p` on `Bool × Bool`. -/
def prodBoolPMF (p : PMF Bool) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun ω : Bool × Bool ↦ p ω.1 * p ω.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_bool_pmf p, mul_one, sum_bool_pmf p])

/-- Unfolding formula for `ProbabilityTheory.prodBoolPMF`. -/
lemma prodBoolPMF_def (p : PMF Bool) :
    prodBoolPMF p =
      PMF.ofFintype (fun ω : Bool × Bool ↦ p ω.1 * p ω.2) (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, sum_bool_pmf p, mul_one, sum_bool_pmf p]) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.prodBoolPMF`. -/
@[simp, grind =]
lemma prodBoolPMF_apply (p : PMF Bool) (ω : Bool × Bool) :
    prodBoolPMF p ω = p ω.1 * p ω.2 := by
  rw [prodBoolPMF_def, PMF.ofFintype_apply]

private lemma prodBoolPMF_toMeasure (p : PMF Bool) :
    (prodBoolPMF p).toMeasure = p.toMeasure.prod p.toMeasure := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rcases ω with ⟨b₁, b₂⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), prodBoolPMF_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₁),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₂)]

private lemma identDistrib_prod_fst_snd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    IdentDistrib (fun ω : Ω × Ω ↦ f ω.1) (fun ω : Ω × Ω ↦ f ω.2) (μ.prod μ) (μ.prod μ) where
  aemeasurable_fst := (hf.comp measurable_fst).aemeasurable
  aemeasurable_snd := (hf.comp measurable_snd).aemeasurable
  map_eq := by
    have h₁ : (μ.prod μ).map (fun ω : Ω × Ω ↦ f ω.1) = μ.map f := by
      rw [← Function.comp_def, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
    have h₂ : (μ.prod μ).map (fun ω : Ω × Ω ↦ f ω.2) = μ.map f := by
      rw [← Function.comp_def, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [h₁, h₂]

/-- Explicit `Bool × Bool` product-PMF witness showing that across general i.i.d.
square-integrable random variables with equal mean `0`, `Var(X₂) > Var(X₁)` can coincide with
`𝔼[min(X₂, Y₂)] > 𝔼[min(X₁, Y₁)]`:
- `(X₁, Y₁)` i.i.d. taking values `-2` and `2` with probabilities `1 / 2` and `1 / 2` has
  `𝔼[X₁] = 0`, `Var(X₁) = 4`, and `𝔼[min(X₁, Y₁)] = -1`;
- `(X₂, Y₂)` i.i.d. taking values `-9` and `1` with probabilities `1 / 10` and `9 / 10` has
  `𝔼[X₂] = 0`, `Var(X₂) = 9`, and `𝔼[min(X₂, Y₂)] = -9 / 10`. -/
theorem exists_iid_twoPoint_variance_lt_and_integral_min_lt :
    ∃ (P₁ P₂ : Measure (Bool × Bool)) (X₁ Y₁ X₂ Y₂ : Bool × Bool → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IndepFun X₁ Y₁ P₁ ∧ IdentDistrib X₁ Y₁ P₁ P₁ ∧
      MemLp X₁ 2 P₁ ∧ MemLp Y₁ 2 P₁ ∧
      IndepFun X₂ Y₂ P₂ ∧ IdentDistrib X₂ Y₂ P₂ P₂ ∧
      MemLp X₂ 2 P₂ ∧ MemLp Y₂ 2 P₂ ∧
      ∫ ω, X₁ ω ∂P₁ = 0 ∧ ∫ ω, Y₁ ω ∂P₁ = 0 ∧
      ∫ ω, X₂ ω ∂P₂ = 0 ∧ ∫ ω, Y₂ ω ∂P₂ = 0 ∧
      Var[X₁; P₁] < Var[X₂; P₂] ∧
      ∫ ω, min (X₁ ω) (Y₁ ω) ∂P₁ < ∫ ω, min (X₂ ω) (Y₂ ω) ∂P₂ := by
  let p₁ : PMF Bool := twoPointPMF (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let p₂ : PMF Bool := twoPointPMF (1 / 10 : ℝ) (by norm_num) (by norm_num)
  let P₁ : Measure (Bool × Bool) := (prodBoolPMF p₁).toMeasure
  let P₂ : Measure (Bool × Bool) := (prodBoolPMF p₂).toMeasure
  let f₁ : Bool → ℝ := fun b ↦ if b then -2 else 2
  let f₂ : Bool → ℝ := fun b ↦ if b then -9 else 1
  let X₁ : Bool × Bool → ℝ := fun ω ↦ f₁ ω.1
  let Y₁ : Bool × Bool → ℝ := fun ω ↦ f₁ ω.2
  let X₂ : Bool × Bool → ℝ := fun ω ↦ f₂ ω.1
  let Y₂ : Bool × Bool → ℝ := fun ω ↦ f₂ ω.2
  have hP₁_prob : IsProbabilityMeasure P₁ := PMF.toMeasure.isProbabilityMeasure _
  have hP₂_prob : IsProbabilityMeasure P₂ := PMF.toMeasure.isProbabilityMeasure _
  have hp₁_prob : IsProbabilityMeasure p₁.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hp₂_prob : IsProbabilityMeasure p₂.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hP₁_prod : P₁ = p₁.toMeasure.prod p₁.toMeasure := prodBoolPMF_toMeasure p₁
  have hP₂_prod : P₂ = p₂.toMeasure.prod p₂.toMeasure := prodBoolPMF_toMeasure p₂
  have hindep₁ : IndepFun X₁ Y₁ P₁ := by
    rw [hP₁_prod]
    exact indepFun_prod Measurable.of_discrete Measurable.of_discrete
  have hindep₂ : IndepFun X₂ Y₂ P₂ := by
    rw [hP₂_prod]
    exact indepFun_prod Measurable.of_discrete Measurable.of_discrete
  have hident₁ : IdentDistrib X₁ Y₁ P₁ P₁ := by
    rw [hP₁_prod]
    exact identDistrib_prod_fst_snd p₁.toMeasure f₁ Measurable.of_discrete
  have hident₂ : IdentDistrib X₂ Y₂ P₂ P₂ := by
    rw [hP₂_prod]
    exact identDistrib_prod_fst_snd p₂.toMeasure f₂ Measurable.of_discrete
  have hmemX₁ : MemLp X₁ 2 P₁ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemY₁ : MemLp Y₁ 2 P₁ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemX₂ : MemLp X₂ 2 P₂ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemY₂ : MemLp Y₂ 2 P₂ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmeanX₁ : ∫ ω, X₁ ω ∂P₁ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanY₁ : ∫ ω, Y₁ ω ∂P₁ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, Y₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanX₂ : ∫ ω, X₂ ω ∂P₂ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanY₂ : ∫ ω, Y₂ ω ∂P₂ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, Y₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hvar₁ : Var[X₁; P₁] = 4 := by
    rw [variance_eq_integral AEMeasurable.of_discrete, hmeanX₁, PMF.integral_eq_sum,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hvar₂ : Var[X₂; P₂] = 9 := by
    rw [variance_eq_integral AEMeasurable.of_discrete, hmeanX₂, PMF.integral_eq_sum,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmin₁ : ∫ ω, min (X₁ ω) (Y₁ ω) ∂P₁ = -1 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, Y₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmin₂ : ∫ ω, min (X₂ ω) (Y₂ ω) ∂P₂ = -9 / 10 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, Y₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  refine ⟨P₁, P₂, X₁, Y₁, X₂, Y₂, hP₁_prob, hP₂_prob, hindep₁, hident₁, hmemX₁, hmemY₁,
    hindep₂, hident₂, hmemX₂, hmemY₂, hmeanX₁, hmeanY₁, hmeanX₂, hmeanY₂, ?_, ?_⟩
  · rw [hvar₁, hvar₂]
    norm_num
  · rw [hmin₁, hmin₂]
    norm_num

end LocationScaleOrderStats
end
end AMMCore

namespace AumannCore
/-!
# Aumann's Agreement Theorem on Finite Probability Spaces

This module formalizes Aumann's agreement theorem (Aumann 1976, *Annals of Statistics* 4(6),
1236–1239) for two agents with finite information partitions over a finite state space $\Omega$
sharing a common prior probability mass function $\mu$:

1. **Information cells and common-knowledge events**:
   - `ProbabilityTheory.infoCell`: the equivalence class $[ω]_r = \{ω' \in \Omega : r(ω, ω')\}$ of
     a state $ω$ under an information equivalence relation `r : Setoid Ω`.
   - `ProbabilityTheory.IsSelfEvident`: an event $K$ is self-evident for agent $r$ if
     $[ω]_r \subseteq K$ for every $ω \in K$.
   - `ProbabilityTheory.IsCommonKnowledgeEvent`: an event $K$ is common knowledge between two
     agents $r_1, r_2$ if $K$ is self-evident for both $r_1$ and $r_2$.
2. **Finite event probabilities and conditional posteriors**:
   - `ProbabilityTheory.finsetProb`: the probability mass $\mu(E) = \sum_{ω \in E} \mu(ω)$ of a
     finite event $E$ under a probability mass function $\mu$.
   - `ProbabilityTheory.condInfoProb`: the posterior probability
     $\mu(E \mid [ω]_r) = \mu([ω]_r \cap E) / \mu([ω]_r)$ assigned to $E$ at state $ω$.
3. **Agreement theorem, specializations, and sharpness**:
   - `ProbabilityTheory.finsetProb_inter_eq_of_isSelfEvident`: if $K$ is self-evident for $r$ and
     the posterior $\mu(E \mid [ω]_r)$ equals $q$ on every positive-probability cell in $K$, then
     $\mu(K \cap E) = q\,\mu(K)$.
   - `ProbabilityTheory.aumann_agreement`: if $K$ is common knowledge between $r_1$ and $r_2$ with
     $\mu(K) > 0$, and the posteriors of $E$ are common knowledge on $K$ with values $q_1$ and
     $q_2$, then $q_1 = q_2$ ("agents cannot agree to disagree").
   - `ProbabilityTheory.aumann_agreement_of_same_partition` and
     `ProbabilityTheory.aumann_agreement_of_common_cell`: immediate agreement when two agents share
     the same partition or the same information cell at a state.
   - `ProbabilityTheory.condInfoProb_top` and
     `ProbabilityTheory.exists_counterexample_without_common_knowledge`: reduction to the prior
     under the trivial partition $\top$ and a three-state counterexample showing necessity of
     common knowledge.

## Main declarations

- `ProbabilityTheory.infoCell`, `ProbabilityTheory.infoCell_def`,
  `ProbabilityTheory.mem_infoCell_iff`, `ProbabilityTheory.self_mem_infoCell`,
  `ProbabilityTheory.infoCell_nonempty`, `ProbabilityTheory.infoCell_eq_of_rel`,
  `ProbabilityTheory.infoCell_eq_iff`, `ProbabilityTheory.infoCell_disjoint_of_not_rel`,
  `ProbabilityTheory.infoCell_top`, `ProbabilityTheory.infoCell_bot`
- `ProbabilityTheory.IsSelfEvident`, `ProbabilityTheory.isSelfEvident_def`,
  `ProbabilityTheory.isSelfEvident_iff`, `ProbabilityTheory.isSelfEvident_empty`,
  `ProbabilityTheory.isSelfEvident_univ`, `ProbabilityTheory.isSelfEvident_infoCell`
- `ProbabilityTheory.IsCommonKnowledgeEvent`, `ProbabilityTheory.isCommonKnowledgeEvent_def`,
  `ProbabilityTheory.isCommonKnowledgeEvent_iff`, `ProbabilityTheory.isCommonKnowledgeEvent_empty`,
  `ProbabilityTheory.isCommonKnowledgeEvent_univ`, `ProbabilityTheory.IsCommonKnowledgeEvent.symm`
- `ProbabilityTheory.finsetProb`, `ProbabilityTheory.finsetProb_def`,
  `ProbabilityTheory.finsetProb_empty`, `ProbabilityTheory.finsetProb_singleton`,
  `ProbabilityTheory.finsetProb_nonneg`, `ProbabilityTheory.finsetProb_univ`,
  `ProbabilityTheory.finsetProb_mono`, `ProbabilityTheory.finsetProb_le_one`,
  `ProbabilityTheory.finsetProb_eq_zero_of_subset`, `ProbabilityTheory.finsetProb_biUnion`
- `ProbabilityTheory.condInfoProb`, `ProbabilityTheory.condInfoProb_def`,
  `ProbabilityTheory.condInfoProb_nonneg`, `ProbabilityTheory.condInfoProb_le_one`,
  `ProbabilityTheory.condInfoProb_eq_of_rel`
- `ProbabilityTheory.finsetProb_inter_eq_of_isSelfEvident`,
  `ProbabilityTheory.aumann_agreement`,
  `ProbabilityTheory.aumann_agreement_of_same_partition`,
  `ProbabilityTheory.aumann_agreement_of_common_cell`,
  `ProbabilityTheory.condInfoProb_top`,
  `ProbabilityTheory.exists_counterexample_without_common_knowledge`
-/



open scoped BigOperators ENNReal


/-! ### Information Cells -/

section InfoCell

variable {Ω : Type*} [Fintype Ω]

/-- The information cell of a state `ω` under an information equivalence relation `r : Setoid Ω`,
consisting of all states in `Ω` indistinguishable from `ω` under `r`. -/
noncomputable def infoCell (r : Setoid Ω) (ω : Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω' ↦ r ω ω')

/-- Unfolding formula for `ProbabilityTheory.infoCell`. -/
theorem infoCell_def (r : Setoid Ω) (ω : Ω) :
    ∃ (_ : DecidablePred (fun ω' ↦ r ω ω')),
      infoCell r ω = Finset.univ.filter (fun ω' ↦ r ω ω') := by
  classical
  refine ⟨inferInstance, ?_⟩
  simp [infoCell]

/-- Membership characterization for `ProbabilityTheory.infoCell`. -/
@[simp]
theorem mem_infoCell_iff (r : Setoid Ω) (ω ω' : Ω) : ω' ∈ infoCell r ω ↔ r ω ω' := by
  classical
  simp [infoCell]

/-- Every state belongs to its own information cell. -/
theorem self_mem_infoCell (r : Setoid Ω) (ω : Ω) : ω ∈ infoCell r ω := by
  simp [Setoid.refl]

/-- Every information cell is nonempty. -/
theorem infoCell_nonempty (r : Setoid Ω) (ω : Ω) : (infoCell r ω).Nonempty :=
  ⟨ω, self_mem_infoCell r ω⟩

/-- Equivalent states under `r` have identical information cells. -/
theorem infoCell_eq_of_rel {r : Setoid Ω} {ω₁ ω₂ : Ω} (h : r ω₁ ω₂) :
    infoCell r ω₁ = infoCell r ω₂ := by
  ext ω'
  simp only [mem_infoCell_iff]
  exact ⟨fun h₁ ↦ Setoid.trans (Setoid.symm h) h₁, fun h₂ ↦ Setoid.trans h h₂⟩

/-- Two information cells coincide if and only if their representative states are equivalent. -/
theorem infoCell_eq_iff (r : Setoid Ω) (ω₁ ω₂ : Ω) :
    infoCell r ω₁ = infoCell r ω₂ ↔ r ω₁ ω₂ := by
  refine ⟨fun h ↦ ?_, infoCell_eq_of_rel⟩
  have hmem : ω₂ ∈ infoCell r ω₁ := h ▸ self_mem_infoCell r ω₂
  exact (mem_infoCell_iff r ω₁ ω₂).mp hmem

/-- Information cells of inequivalent states are disjoint. -/
theorem infoCell_disjoint_of_not_rel {r : Setoid Ω} {ω₁ ω₂ : Ω} (h : ¬ r ω₁ ω₂) :
    Disjoint (infoCell r ω₁) (infoCell r ω₂) := by
  rw [Finset.disjoint_left]
  intro ω' h₁ h₂
  rw [mem_infoCell_iff] at h₁ h₂
  exact h (Setoid.trans h₁ (Setoid.symm h₂))

/-- Under the indiscrete partition `⊤` (complete ignorance), every information cell is `univ`. -/
@[simp]
theorem infoCell_top (ω : Ω) : infoCell (⊤ : Setoid Ω) ω = Finset.univ := by
  ext ω'
  simp

/-- Under the discrete partition `⊥` (full information), each information cell is a singleton. -/
@[simp]
theorem infoCell_bot (ω : Ω) : infoCell (⊥ : Setoid Ω) ω = {ω} := by
  ext ω'
  simp [eq_comm]

end InfoCell

/-! ### Self-Evident and Common-Knowledge Events -/

section CommonKnowledge

variable {Ω : Type*} [Fintype Ω]

/-- An event `K : Finset Ω` is self-evident under an information partition `r : Setoid Ω` if
whenever `ω ∈ K`, the entire information cell `infoCell r ω` is contained in `K`. -/
def IsSelfEvident (r : Setoid Ω) (K : Finset Ω) : Prop :=
  ∀ ω ∈ K, infoCell r ω ⊆ K

/-- Unfolding identity for `ProbabilityTheory.IsSelfEvident`. -/
theorem isSelfEvident_def (r : Setoid Ω) (K : Finset Ω) :
    IsSelfEvident r K = ∀ ω ∈ K, infoCell r ω ⊆ K :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSelfEvident`. -/
theorem isSelfEvident_iff (r : Setoid Ω) (K : Finset Ω) :
    IsSelfEvident r K ↔ ∀ ω ∈ K, infoCell r ω ⊆ K :=
  Iff.rfl

/-- The empty event is self-evident for every information partition. -/
@[simp]
theorem isSelfEvident_empty (r : Setoid Ω) : IsSelfEvident r ∅ := by
  intro ω hω
  simp at hω

/-- The whole state space `Finset.univ` is self-evident for every information partition. -/
@[simp]
theorem isSelfEvident_univ (r : Setoid Ω) : IsSelfEvident r Finset.univ := by
  intro ω _
  exact Finset.subset_univ _

/-- Every information cell `infoCell r ω` is self-evident under `r`. -/
theorem isSelfEvident_infoCell (r : Setoid Ω) (ω : Ω) : IsSelfEvident r (infoCell r ω) := by
  intro ω' hω'
  rw [mem_infoCell_iff] at hω'
  rw [infoCell_eq_of_rel (Setoid.symm hω')]

/-- An event `K : Finset Ω` is common knowledge between two agents with information partitions
`r₁` and `r₂` if `K` is self-evident under both `r₁` and `r₂`. -/
def IsCommonKnowledgeEvent (r₁ r₂ : Setoid Ω) (K : Finset Ω) : Prop :=
  IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K

/-- Unfolding identity for `ProbabilityTheory.IsCommonKnowledgeEvent`. -/
theorem isCommonKnowledgeEvent_def (r₁ r₂ : Setoid Ω) (K : Finset Ω) :
    IsCommonKnowledgeEvent r₁ r₂ K = (IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsCommonKnowledgeEvent`. -/
theorem isCommonKnowledgeEvent_iff (r₁ r₂ : Setoid Ω) (K : Finset Ω) :
    IsCommonKnowledgeEvent r₁ r₂ K ↔ IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K :=
  Iff.rfl

/-- The empty event is common knowledge for any pair of information partitions. -/
@[simp]
theorem isCommonKnowledgeEvent_empty (r₁ r₂ : Setoid Ω) :
    IsCommonKnowledgeEvent r₁ r₂ ∅ :=
  ⟨isSelfEvident_empty r₁, isSelfEvident_empty r₂⟩

/-- The full state space `Finset.univ` is common knowledge for any pair of partitions. -/
@[simp]
theorem isCommonKnowledgeEvent_univ (r₁ r₂ : Setoid Ω) :
    IsCommonKnowledgeEvent r₁ r₂ Finset.univ :=
  ⟨isSelfEvident_univ r₁, isSelfEvident_univ r₂⟩

/-- Symmetry of `ProbabilityTheory.IsCommonKnowledgeEvent` in the two agents. -/
theorem IsCommonKnowledgeEvent.symm {r₁ r₂ : Setoid Ω} {K : Finset Ω}
    (h : IsCommonKnowledgeEvent r₁ r₂ K) : IsCommonKnowledgeEvent r₂ r₁ K :=
  ⟨h.2, h.1⟩

end CommonKnowledge

/-! ### Finite Event Probability and Conditional Information Probability -/

section Probability

variable {Ω : Type*}

/-- The real-valued probability of a finite event `E : Finset Ω` under a probability mass
function `μ : PMF Ω`. -/
noncomputable def finsetProb (μ : PMF Ω) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, (μ ω).toReal

/-- Unfolding formula for `ProbabilityTheory.finsetProb`. -/
theorem finsetProb_def (μ : PMF Ω) (E : Finset Ω) :
    finsetProb μ E = ∑ ω ∈ E, (μ ω).toReal :=
  rfl

/-- The probability of the empty event is `0`. -/
@[simp]
theorem finsetProb_empty (μ : PMF Ω) : finsetProb μ ∅ = 0 := by
  simp [finsetProb]

/-- The probability of a singleton event `{ω}` equals `(μ ω).toReal`. -/
@[simp]
theorem finsetProb_singleton (μ : PMF Ω) (ω : Ω) : finsetProb μ {ω} = (μ ω).toReal := by
  simp [finsetProb]

/-- Event probabilities are non-negative. -/
theorem finsetProb_nonneg (μ : PMF Ω) (E : Finset Ω) : 0 ≤ finsetProb μ E :=
  Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

/-- The probability of the entire finite state space `Finset.univ` is `1`. -/
@[simp]
theorem finsetProb_univ [Fintype Ω] (μ : PMF Ω) : finsetProb μ Finset.univ = 1 := by
  have hsum : ∑ ω : Ω, μ ω = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hne : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω ≠ ⊤ := fun ω _ ↦ μ.apply_ne_top ω
  rw [finsetProb, ← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Monotonicity of `ProbabilityTheory.finsetProb` with respect to event inclusion. -/
theorem finsetProb_mono (μ : PMF Ω) {E₁ E₂ : Finset Ω} (h : E₁ ⊆ E₂) :
    finsetProb μ E₁ ≤ finsetProb μ E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Every finite event has probability at most `1`. -/
theorem finsetProb_le_one (μ : PMF Ω) (E : Finset Ω) :
    finsetProb μ E ≤ 1 := by
  have hne : ∀ ω ∈ E, μ ω ≠ ⊤ := fun ω _ ↦ μ.apply_ne_top ω
  have hsum : ∑ ω ∈ E, μ ω ≤ 1 := by
    calc
      ∑ ω ∈ E, μ ω ≤ ∑' ω, μ ω := ENNReal.sum_le_tsum E
      _ = 1 := μ.tsum_coe
  rw [finsetProb, ← ENNReal.toReal_sum hne, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hsum

/-- Any sub-event of a zero-probability event has probability `0`. -/
theorem finsetProb_eq_zero_of_subset (μ : PMF Ω) {E₁ E₂ : Finset Ω}
    (hsub : E₁ ⊆ E₂) (hzero : finsetProb μ E₂ = 0) : finsetProb μ E₁ = 0 :=
  le_antisymm (hzero ▸ finsetProb_mono μ hsub) (finsetProb_nonneg μ E₁)

/-- Finite additivity of `ProbabilityTheory.finsetProb` over pairwise disjoint families. -/
theorem finsetProb_biUnion {ι : Type*} [DecidableEq Ω] (μ : PMF Ω)
    {s : Finset ι} {t : ι → Finset Ω} (hd : (s : Set ι).PairwiseDisjoint t) :
    finsetProb μ (s.biUnion t) = ∑ i ∈ s, finsetProb μ (t i) := by
  simp only [finsetProb]
  exact Finset.sum_biUnion hd

/-- The conditional probability of an event `E` given the information cell `infoCell r ω` of
agent `r` at state `ω`, defined by `finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω)`
(taking value `0` on null cells via real division by zero). -/
noncomputable def condInfoProb [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) : ℝ :=
  finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω)

/-- Unfolding formula for `ProbabilityTheory.condInfoProb`. -/
theorem condInfoProb_def [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ r E ω = finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω) :=
  rfl

/-- Conditional information probabilities are non-negative. -/
theorem condInfoProb_nonneg [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    0 ≤ condInfoProb μ r E ω :=
  div_nonneg (finsetProb_nonneg μ _) (finsetProb_nonneg μ _)

/-- Conditional information probabilities are bounded above by `1`. -/
theorem condInfoProb_le_one [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ r E ω ≤ 1 := by
  rw [condInfoProb_def]
  exact div_le_one_of_le₀ (finsetProb_mono μ Finset.inter_subset_left) (finsetProb_nonneg μ _)

/-- Equivalent states under `r` yield identical conditional probabilities. -/
theorem condInfoProb_eq_of_rel [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) {r : Setoid Ω} (E : Finset Ω) {ω₁ ω₂ : Ω} (h : r ω₁ ω₂) :
    condInfoProb μ r E ω₁ = condInfoProb μ r E ω₂ := by
  simp only [condInfoProb_def, infoCell_eq_of_rel h]

end Probability

/-! ### Aumann's Agreement Theorem and Specializations -/

section Agreement

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private lemma image_infoCell_pairwiseDisjoint (r : Setoid Ω) (K : Finset Ω) :
    ((K.image (infoCell r) : Finset (Finset Ω)) : Set (Finset Ω)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨ω₁, _, rfl⟩
  rcases hC₂ with ⟨ω₂, _, rfl⟩
  apply infoCell_disjoint_of_not_rel
  intro hrel
  exact hne (infoCell_eq_of_rel hrel)

private lemma image_infoCell_biUnion_eq {r : Setoid Ω} {K : Finset Ω} (hK : IsSelfEvident r K) :
    (K.image (infoCell r)).biUnion id = K := by
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, ⟨ω₀, hω₀, rfl⟩, hω⟩
    exact hK ω₀ hω₀ hω
  · intro hω
    exact ⟨infoCell r ω, ⟨ω, hω, rfl⟩, self_mem_infoCell r ω⟩

private lemma image_infoCell_biUnion_inter_eq {r : Setoid Ω} {K : Finset Ω}
    (hK : IsSelfEvident r K) (E : Finset Ω) :
    (K.image (infoCell r)).biUnion (fun C ↦ C ∩ E) = K ∩ E := by
  ext ω
  have h1 : ω ∈ (K.image (infoCell r)).biUnion (fun C ↦ C ∩ E) ↔
      ω ∈ (K.image (infoCell r)).biUnion id ∧ ω ∈ E := by
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, id_eq,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨⟨a, ha, h1⟩, h2⟩, fun ⟨⟨a, ha, h1⟩, h2⟩ ↦ ⟨a, ha, h1, h2⟩⟩
  rw [h1, image_infoCell_biUnion_eq hK, Finset.mem_inter]

/-- **Law of total probability on a self-evident event**: if `K` is self-evident under `r` and
the conditional probability `condInfoProb μ r E ω` equals `q` at every state `ω ∈ K` whose
information cell has nonzero probability, then `finsetProb μ (K ∩ E) = q * finsetProb μ K`. -/
theorem finsetProb_inter_eq_of_isSelfEvident
    (μ : PMF Ω) {r : Setoid Ω} {K : Finset Ω} (E : Finset Ω) (q : ℝ)
    (hK : IsSelfEvident r K)
    (hq : ∀ ω ∈ K, finsetProb μ (infoCell r ω) ≠ 0 → condInfoProb μ r E ω = q) :
    finsetProb μ (K ∩ E) = q * finsetProb μ K := by
  let cells : Finset (Finset Ω) := K.image (infoCell r)
  have hdisj : (cells : Set (Finset Ω)).PairwiseDisjoint id :=
    image_infoCell_pairwiseDisjoint r K
  have hdisjInter : (cells : Set (Finset Ω)).PairwiseDisjoint (fun C ↦ C ∩ E) :=
    fun C₁ h₁ C₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hKsum : finsetProb μ K = ∑ C ∈ cells, finsetProb μ C := by
    conv_lhs => rw [← image_infoCell_biUnion_eq hK]
    exact finsetProb_biUnion μ hdisj
  have hKEsum : finsetProb μ (K ∩ E) = ∑ C ∈ cells, finsetProb μ (C ∩ E) := by
    conv_lhs => rw [← image_infoCell_biUnion_inter_eq hK E]
    exact finsetProb_biUnion μ hdisjInter
  have hterm : ∀ C ∈ cells, finsetProb μ (C ∩ E) = q * finsetProb μ C := by
    intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨ω, hω, rfl⟩
    by_cases hzero : finsetProb μ (infoCell r ω) = 0
    · have hsub : finsetProb μ (infoCell r ω ∩ E) = 0 :=
        finsetProb_eq_zero_of_subset μ Finset.inter_subset_left hzero
      rw [hzero, hsub, mul_zero]
    · have hcond : finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω) = q :=
        hq ω hω hzero
      exact (div_eq_iff hzero).mp hcond
  rw [hKEsum, hKsum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Aumann's Agreement Theorem** (Aumann 1976): if two agents with information partitions
`r₁` and `r₂` share a common prior `μ`, if `K` is a common-knowledge event of positive
probability (`0 < finsetProb μ K`), and if on `K` the agents' posterior probabilities for an
event `E` (whenever defined on positive-probability cells) are constantly `q₁` and `q₂`, then
`q₁ = q₂`. Two Bayesian agents with a common prior cannot agree to disagree. -/
theorem aumann_agreement
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} {K : Finset Ω} (E : Finset Ω) {q₁ q₂ : ℝ}
    (hCK : IsCommonKnowledgeEvent r₁ r₂ K)
    (hK : 0 < finsetProb μ K)
    (hq₁ : ∀ ω ∈ K, finsetProb μ (infoCell r₁ ω) ≠ 0 → condInfoProb μ r₁ E ω = q₁)
    (hq₂ : ∀ ω ∈ K, finsetProb μ (infoCell r₂ ω) ≠ 0 → condInfoProb μ r₂ E ω = q₂) :
    q₁ = q₂ := by
  have h1 : finsetProb μ (K ∩ E) = q₁ * finsetProb μ K :=
    finsetProb_inter_eq_of_isSelfEvident μ E q₁ hCK.1 hq₁
  have h2 : finsetProb μ (K ∩ E) = q₂ * finsetProb μ K :=
    finsetProb_inter_eq_of_isSelfEvident μ E q₂ hCK.2 hq₂
  exact mul_right_cancel₀ (ne_of_gt hK) (h1.symm.trans h2)

/-- Agents with identical information partitions agree at every state. -/
theorem aumann_agreement_of_same_partition
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} (E : Finset Ω) (hr : r₁ = r₂) (ω : Ω) :
    condInfoProb μ r₁ E ω = condInfoProb μ r₂ E ω := by
  subst hr
  rfl

/-- Agents whose information cells coincide at a state `ω₀` assign the same conditional
probability to every event `E` at `ω₀`. -/
theorem aumann_agreement_of_common_cell
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} (E : Finset Ω) {ω₀ : Ω}
    (hcell : infoCell r₁ ω₀ = infoCell r₂ ω₀) :
    condInfoProb μ r₁ E ω₀ = condInfoProb μ r₂ E ω₀ := by
  simp only [condInfoProb_def, hcell]

/-- Under the indiscrete partition `⊤` (complete ignorance), the conditional probability at every
state reduces to the unconditional prior probability `finsetProb μ E`. -/
@[simp]
theorem condInfoProb_top (μ : PMF Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ (⊤ : Setoid Ω) E ω = finsetProb μ E := by
  simp [condInfoProb_def]

/-- **Sharpness counterexample without common knowledge**: on a three-state uniform probability
space `Fin 3`, if agent 1 observes the partition `{{0, 1}, {2}}` and agent 2 observes
`{{0}, {1, 2}}`, then at state `0` agent 1 assigns posterior `1 / 2` to `E = {0}` while
agent 2 assigns posterior `1`, so disagreement (`1 / 2 ≠ 1`) occurs when the posteriors are
not common knowledge. -/
theorem exists_counterexample_without_common_knowledge :
    ∃ (μ : PMF (Fin 3)) (r₁ r₂ : Setoid (Fin 3)) (E : Finset (Fin 3)) (ω₀ : Fin 3),
      condInfoProb μ r₁ E ω₀ = 1 / 2 ∧
      condInfoProb μ r₂ E ω₀ = 1 ∧
      condInfoProb μ r₁ E ω₀ ≠ condInfoProb μ r₂ E ω₀ := by
  have hsum3 : ∑ _ : Fin 3, (3 : ℝ≥0∞)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let μ : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) hsum3
  let r₁ : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 2))
  let r₂ : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 0))
  have hμ : ∀ i : Fin 3, (μ i).toReal = 1 / 3 := by
    intro i
    simp [μ, PMF.ofFintype_apply]
  have hc₁ : condInfoProb μ r₁ {0} 0 = 1 / 2 := by
    have hcell₁ : infoCell r₁ 0 = ({0, 1} : Finset (Fin 3)) := by
      ext x
      fin_cases x <;> simp [r₁, Setoid.ker, Function.onFun]
    have hinter₁ : infoCell r₁ 0 ∩ ({0} : Finset (Fin 3)) = {0} := by
      rw [hcell₁]
      ext x
      fin_cases x <;> simp
    have hp₁ : finsetProb μ (infoCell r₁ 0) = 2 / 3 := by
      rw [hcell₁, finsetProb_def, Finset.sum_pair (by decide), hμ 0, hμ 1]
      ring
    have hpE₁ : finsetProb μ (infoCell r₁ 0 ∩ {0}) = 1 / 3 := by
      rw [hinter₁, finsetProb_singleton, hμ 0]
    rw [condInfoProb_def, hpE₁, hp₁]
    norm_num
  have hc₂ : condInfoProb μ r₂ {0} 0 = 1 := by
    have hcell₂ : infoCell r₂ 0 = ({0} : Finset (Fin 3)) := by
      ext x
      fin_cases x <;> simp [r₂, Setoid.ker, Function.onFun]
    have hinter₂ : infoCell r₂ 0 ∩ ({0} : Finset (Fin 3)) = {0} := by
      rw [hcell₂]
      simp
    have hp₂ : finsetProb μ (infoCell r₂ 0) = 1 / 3 := by
      rw [hcell₂, finsetProb_singleton, hμ 0]
    have hpE₂ : finsetProb μ (infoCell r₂ 0 ∩ {0}) = 1 / 3 := by
      rw [hinter₂, finsetProb_singleton, hμ 0]
    rw [condInfoProb_def, hpE₂, hp₂]
    norm_num
  refine ⟨μ, r₁, r₂, {0}, 0, hc₁, hc₂, ?_⟩
  rw [hc₁, hc₂]
  norm_num

end Agreement
end AumannCore

/-! ### Secondary Share Liquidity & Attester Consensus Bridge -/

section LiquidityConsensusBridge

open MeasureTheory

/-- **Interest-free constant-function market maker (CFMM) liquidity properties:**
On any valid CFMM `M` and reserve grid `G` at any interval `j`:
1. adjacent tick reserves are strictly positive, and both discrete buy and sell exchange rates
   are strictly positive (zero interest, zero borrowing);
2. adjacent-tick buy and sell exchange rates satisfy exact duality
   `M.buyRateAt G j.succ = M.sellRateAt G j.castSucc`. -/
theorem interest_free_cfmm_liquidity_duality
    (M : AMMCore.ConstantFunctionMarketMaker) (G : AMMCore.ReserveGrid)
    [AMMCore.IsCFMM M] [AMMCore.IsReserveGrid G] (j : Fin (2 * G.halfLen)) :
    0 < G.grid j.castSucc ∧
    0 < G.grid j.succ ∧
    0 < M.buyRate G j ∧
    0 < M.sellRate G j ∧
    M.buyRateAt G j.succ = M.sellRateAt G j.castSucc :=
  ⟨G.pos j.castSucc, G.pos j.succ, M.buyRate_pos G j, M.sellRate_pos G j,
   M.buyRateAt_succ_eq_sellRateAt G j⟩

/-- **Aumann's Agreement Theorem for evidence attesters + sharp no-common-knowledge boundary:**
1. If two common-prior attesters with finite information partitions `r₁, r₂` share a positive-mass
   common-knowledge event `K` on which their conditional posteriors for an insured-claim event `E`
   are constantly `q₁` and `q₂`, then `q₁ = q₂` (they cannot agree to disagree).
2. Without common knowledge, strict posterior disagreement `1 / 2 ≠ 1` persists even under a common
   uniform prior on 3 states (`exists_counterexample_without_common_knowledge`). -/
theorem attester_common_knowledge_consensus_and_limit :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
      (μ : PMF Ω) {r₁ r₂ : Setoid Ω} {K : Finset Ω} (E : Finset Ω) {q₁ q₂ : ℝ},
      AumannCore.IsCommonKnowledgeEvent r₁ r₂ K →
      0 < AumannCore.finsetProb μ K →
      (∀ ω ∈ K, AumannCore.finsetProb μ (AumannCore.infoCell r₁ ω) ≠ 0 →
        AumannCore.condInfoProb μ r₁ E ω = q₁) →
      (∀ ω ∈ K, AumannCore.finsetProb μ (AumannCore.infoCell r₂ ω) ≠ 0 →
        AumannCore.condInfoProb μ r₂ E ω = q₂) →
      q₁ = q₂) ∧
    (∃ (μ : PMF (Fin 3)) (r₁ r₂ : Setoid (Fin 3)) (E : Finset (Fin 3)) (ω₀ : Fin 3),
      AumannCore.condInfoProb μ r₁ E ω₀ = 1 / 2 ∧
      AumannCore.condInfoProb μ r₂ E ω₀ = 1 ∧
      AumannCore.condInfoProb μ r₁ E ω₀ ≠ AumannCore.condInfoProb μ r₂ E ω₀) :=
  by
  refine ⟨?_, AumannCore.exists_counterexample_without_common_knowledge⟩
  intro Ω _ _ μ r₁ r₂ K E q₁ q₂ hCK hK hq₁ hq₂
  exact AumannCore.aumann_agreement μ E hCK hK hq₁ hq₂

end LiquidityConsensusBridge

end OwnershipAMMAndConsensus

#print axioms OwnershipAMMAndConsensus.AMMCore.ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt
#print axioms OwnershipAMMAndConsensus.AMMCore.marginalRate_cpmmPriceGrid
#print axioms OwnershipAMMAndConsensus.AMMCore.buyRate_cpmmPriceGrid
#print axioms OwnershipAMMAndConsensus.AMMCore.sellRate_cpmmPriceGrid
#print axioms OwnershipAMMAndConsensus.AumannCore.aumann_agreement
#print axioms OwnershipAMMAndConsensus.AumannCore.exists_counterexample_without_common_knowledge
#print axioms OwnershipAMMAndConsensus.interest_free_cfmm_liquidity_duality
#print axioms OwnershipAMMAndConsensus.attester_common_knowledge_consensus_and_limit
