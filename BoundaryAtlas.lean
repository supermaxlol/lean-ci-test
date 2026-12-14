/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DomainAtlas
import RamseyLimits
import StrategicIssuance
import FundingProvider
import ReserveExit
import CRRAOverlapSaving
import FiatNoBubble
import StoneGearyComplements

/-!
# Mathematical boundary atlas, Stages 984-1038 (Stage 1039)

This stage proves nothing new. It collects the boundary and counterexample theorems of Stages
984-1038 into one indexed list. Each entry `bNN_…` is an `alias` of the original theorem, so its
statement is exactly the original one and its proof is the original proof. The docstring of each
entry says the result and the condition under which it holds. The stage note
`docs/stages/1039_BoundaryAtlas.md` gives the same list as a table.

Stage 1027 (`DomainAtlas`) already restates several of the entries below for the economy of
Stage 1024. Where it adds nothing beyond the original, the original is listed. Stage 1038 has no
boundary theorem. Stage 1035's boundary is entry B52.

**Index.**

* Many savers and ties: `b01` to `b03` (Stages 989, 993).
* Ramsey intensity: `b04` to `b06` (Stages 1000, 1001).
* Labour and the integrated economy: `b07` to `b15` (Stages 1009, 1013, 1016).
* Horizons and growth: `b16`, `b17` (Stages 1020, 1022).
* Infinite-horizon boundaries: `b18` to `b24` (Stage 1023).
* Domain atlas: `b25` to `b27` (Stage 1027).
* Trading and issuance: `b28` to `b31` (Stages 1030, 1031).
* Credit and reserves: `b32` to `b39` (Stages 1032, 1033).
* Overlap saving beyond log utility: `b40` to `b42` (Stage 1034).
* Valuation and fiat money: `b43` to `b51` (Stages 1036, 1037).
* Gross complements: `b52` (Stage 1035).

Status: **PROVED** (by import). The entries are **NEGATIVE** results or sharp boundaries, as
labelled in the stage note.

**Not claimed here.** Completeness beyond the theorems listed: a boundary stated only in a stage
note, without a theorem, is not an entry. Boundaries of stages before 984 (collected in
`docs/PROVED_LIMITS.md`).
-/

namespace BoundaryAtlas

/-! ## Many savers and ties (Stages 989, 993) -/

/-- B01 (989). With `γ = 0` or `λ = 1` and two households, two different stationary splits. -/
alias b01_many_saver_not_unique := ManySaverBoundary.not_unique

/-- B02 (989). With `γ = 0` or `λ = 1`, every vertex `e_k` with `κ_k > 0` is stationary. -/
alias b02_vertex_fixed := ManySaverBoundary.vertex_fixed

/-- B03 (993). With `λ = 1`, a tied set of savers keeps any split supported on it. -/
alias b03_tie_continuum := TiedSavers.tie_continuum

/-! ## Ramsey intensity (Stages 1000, 1001) -/

/-- B04 (1000). `K*_δ` falls when `α` rises from `1/2` to `2/3` (`A = 1`, `β = 1/2`, `δ = 1`). -/
alias b04_kstar_alpha_not_mono := RamseySpeed.kstar_alpha_not_mono

/-- B05 (1001). With `δ = 0`, `K*_0` exceeds any bound for some `β < 1`. -/
alias b05_no_wear_unbounded := RamseyLimits.no_wear_unbounded

/-- B06 (1001). With `δ = 0`, `K*_0 → ∞` as `β → 1⁻`. -/
alias b06_no_wear_diverges := RamseyLimits.no_wear_diverges

/-! ## Labour and the integrated economy (Stages 1009, 1013, 1016) -/

/-- B07 (1009). If `w* < φ_h ρ* L_w`, the interior formula `L*` lies below labour at every
capital, so it fails at the holder's corner. -/
alias b07_formula_fails_corner := LabourConverge.formula_fails_corner

/-- B08 (1009). With `δ = 0`, capital tends to `+∞` from every start. -/
alias b08_no_depreciation_diverges := LabourConverge.no_depreciation_diverges

/-- B09 (1009). With `s = 0`, capital tends to `0`. -/
alias b09_no_saving_collapses := LabourConverge.no_saving_collapses

/-- B10 (1013). With `δ = 1`, the unit price is `0` and any issue raises `0`. -/
alias b10_full_depreciation_breaks := IntegratedIssuance.full_depreciation_breaks

/-- B11 (1016). With `δ = 0`, no stationary equilibrium, and capital tends to `+∞`. -/
alias b11_delta_zero_fails := IntegratedStability.delta_zero_fails

/-- B12 (1016). With `λ = 1` and equal fractions, any split on the simplex gives a stationary
state with the same aggregates. -/
alias b12_lambda_one_not_unique := IntegratedStability.lambda_one_not_unique

/-- B13 (1016). With `λ = 1` and equal fractions, the share map fixes every split. -/
alias b13_lambda_one_continuum := IntegratedStability.lambda_one_continuum

/-- B14 (1016). With `λ = 1` and `κ_k < κ_h`, `x_0 h > 0`, household `k`'s share tends to `0`. -/
alias b14_lambda_one_vanishes := IntegratedStability.lambda_one_vanishes

/-- B15 (1016). With `s ≠ s*`, the stationary intensity is not the Ramsey intensity `K*_δ`. -/
alias b15_wrong_saving_limit := IntegratedStability.wrong_saving_limit

/-! ## Horizons and growth (Stages 1020, 1022) -/

/-- B16 (1020). Horizon-`T` equilibria converge in the product topology, not uniformly in `t`. -/
alias b16_horizon_not_uniform := HorizonLimit.not_uniform

/-- B17 (1022). Saving moves the detrended level, not the growth rate `g`. -/
alias b17_saving_level_not_growth := BalancedGrowthPath.saving_level_not_growth

/-! ## Infinite-horizon boundaries (Stage 1023) -/

/-- B18 (1023). `δ = 0`: equilibria exist, capital tends to `+∞`, no stationary state. -/
alias b18_delta_zero := InfiniteBoundary.delta_zero

/-- B19 (1023). `δ = 1`: `γ_t = 0`, and no issuance rate finances positive investment. -/
alias b19_delta_one := InfiniteBoundary.delta_one

/-- B20 (1023). `λ = 1`, `κ_k < κ_h`, `x_0 h > 0`: `x_t k → 0` in every equilibrium. -/
alias b20_lambda_one_vanishes := InfiniteBoundary.lambda_one_vanishes'

/-- B21 (1023). `λ = 1`, equal fractions: every split is a stationary infinite-horizon
equilibrium. -/
alias b21_lambda_one_any_split := InfiniteBoundary.lambda_one_any_split

/-- B22 (1023). `s ≠ s*`: `K_t / L_t → k_s ≠ K*_δ`. -/
alias b22_wrong_saving := InfiniteBoundary.wrong_saving

/-- B23 (1023). `s = 0`: capital tends to `0`. -/
alias b23_no_saving := InfiniteBoundary.no_saving

/-- B24 (1023). `δ + g ≤ 0`: no balanced growth path, detrended capital tends to `+∞`. -/
alias b24_growth_no_bgp := InfiniteBoundary.growth_no_bgp

/-! ## Domain atlas (Stage 1027) -/

/-- B25 (1027). `k_s` falls when `α` rises from `1/2` to `2/3` (`A = 1`, `s = 1/4`, `δ = 1/2`). -/
alias b25_ks_alpha_not_mono := DomainAtlas.ks_alpha_not_mono

/-- B26 (1027). `λ = 1`, `κ_k < κ_h`: no positive floor on household `k`'s share. -/
alias b26_lambda_one_no_floor := DomainAtlas.lambda_one_no_floor

/-- B27 (1027). `δ + g ≤ 0` in a valid economy: no balanced growth. -/
alias b27_no_balanced_growth := DomainAtlas.no_balanced_growth

/-! ## Trading and issuance (Stages 1030, 1031) -/

/-- B28 (1030). With cash and units present, the secondary market clears only at `p = v`. -/
alias b28_clearing_iff := SecondaryTrading.clearing_iff

/-- B29 (1030). An issue price below `p*` gives an arbitrage through the secondary market. -/
alias b29_round_trip := SecondaryTrading.round_trip

/-- B30 (1031). Against captive buyers, the issuer has no best price. -/
alias b30_no_monopoly_optimum := StrategicIssuance.no_monopoly_optimum

/-- B31 (1031). With an equal grant (`λ < 1`, `γ > 0`), no price makes every transfer zero. -/
alias b31_grant_no_free_price := StrategicIssuance.grant_no_free_price

/-! ## Credit and reserves (Stages 1032, 1033) -/

/-- B32 (1032). If output falls short of the principal in a state of positive weight, an
interest-free lender expects less than the principal. -/
alias b32_provider_loss_pos := FundingProvider.provider_loss_pos

/-- B33 (1032). On `min y < I ≤ E y`, ownership finance funds the project and no interest-free
contract does. -/
alias b33_funding_gap := FundingProvider.funding_gap

/-- B34 (1032). The two-state example of the funding gap. -/
alias b34_example_gap := FundingProvider.example_gap

/-- B35 (1033). A reserve below `ρ*` fails at the largest exit and loss. -/
alias b35_reserve_sharp := ReserveExit.sharp

/-- B36 (1033). When exits exceed the cash left after claims, staying is worth less than NAV. -/
alias b36_run_incentive := ReserveExit.run_incentive

/-- B37 (1033). If every holder exits, the fund cannot pay NAV when `ρ < 1`, `φ < 1`. -/
alias b37_full_run_fails := ReserveExit.full_run_fails

/-- B38 (1033). The numerical run example. -/
alias b38_example_run := ReserveExit.example_run

/-- B39 (1033). Without restoring, a steady exit share drains the cash. -/
alias b39_reserve_drains := ReserveExit.drains

/-! ## Overlap saving beyond log utility (Stage 1034) -/

/-- B40 (1034). For CRRA utility other than log (`ρ ≠ 0`, `ρ < 1`), the saving rate depends on
the return: the log fixed-share rule holds for no other CRRA utility. -/
alias b40_srate_injective := CRRAOverlapSaving.srate_injective

/-- B41 (1034). With risk aversion `2`, the proportional (log) portfolio rule is strictly worse
than the CRRA optimum in the two-state example. -/
alias b41_proportional_not_crra := CRRAOverlapSaving.proportional_not_crra

/-- B42 (1034). Under log utility, the CRRA spending of the example is strictly worse than the
proportional rule. -/
alias b42_crra_not_log := CRRAOverlapSaving.crra_not_log

/-! ## Valuation and fiat money (Stages 1036, 1037) -/

/-- B43 (1036). At `β = 1` with a constant dividend, no bounded forward value. -/
alias b43_beta_one_no_bounded := ForwardValuation.beta_one_no_bounded

/-- B44 (1036). For `β ≥ 1` the forward value is not unique. -/
alias b44_beta_ge_one_not_unique := ForwardValuation.beta_ge_one_not_unique

/-- B45 (1036). Dividends `(1/β)^t`: no bounded forward value. -/
alias b45_unbounded_no_bounded := ForwardValuation.unbounded_no_bounded

/-- B46 (1036). Dividends `(1/β)^t`: the discounted sum diverges. -/
alias b46_unbounded_not_summable := ForwardValuation.unbounded_not_summable

/-- B47 (1036). A bubble term `c (1/β)^t`, `c ≠ 0`, is unbounded. -/
alias b47_bubble_unbounded := ForwardValuation.bubble_unbounded

/-- B48 (1037). Fiat money priced with transversality is worth nothing. -/
alias b48_no_bubble := FiatNoBubble.no_bubble

/-- B49 (1037). A positive constant price of fiat money violates the Euler equation. -/
alias b49_constant_not_priced := FiatNoBubble.constant_not_priced

/-- B50 (1037). Every positive Euler path of fiat money violates transversality. -/
alias b50_euler_path_not_tvc := FiatNoBubble.euler_path_not_tvc

/-- B51 (1037). Finitely many households with individual transversality: fiat money has zero
value. -/
alias b51_fiat_zero := FiatNoBubble.fiat_zero

/-- B52 (1035). Stone-Geary demand with subsistence equal to capacity: two equilibria, so
uniqueness fails at the boundary `γ = K`. -/
alias b52_les_two_equilibria := StoneGearyComplements.les_two_equilibria

end BoundaryAtlas

#print axioms BoundaryAtlas.b01_many_saver_not_unique
#print axioms BoundaryAtlas.b02_vertex_fixed
#print axioms BoundaryAtlas.b03_tie_continuum
#print axioms BoundaryAtlas.b04_kstar_alpha_not_mono
#print axioms BoundaryAtlas.b05_no_wear_unbounded
#print axioms BoundaryAtlas.b06_no_wear_diverges
#print axioms BoundaryAtlas.b07_formula_fails_corner
#print axioms BoundaryAtlas.b08_no_depreciation_diverges
#print axioms BoundaryAtlas.b09_no_saving_collapses
#print axioms BoundaryAtlas.b10_full_depreciation_breaks
#print axioms BoundaryAtlas.b11_delta_zero_fails
#print axioms BoundaryAtlas.b12_lambda_one_not_unique
#print axioms BoundaryAtlas.b13_lambda_one_continuum
#print axioms BoundaryAtlas.b14_lambda_one_vanishes
#print axioms BoundaryAtlas.b15_wrong_saving_limit
#print axioms BoundaryAtlas.b16_horizon_not_uniform
#print axioms BoundaryAtlas.b17_saving_level_not_growth
#print axioms BoundaryAtlas.b18_delta_zero
#print axioms BoundaryAtlas.b19_delta_one
#print axioms BoundaryAtlas.b20_lambda_one_vanishes
#print axioms BoundaryAtlas.b21_lambda_one_any_split
#print axioms BoundaryAtlas.b22_wrong_saving
#print axioms BoundaryAtlas.b23_no_saving
#print axioms BoundaryAtlas.b24_growth_no_bgp
#print axioms BoundaryAtlas.b25_ks_alpha_not_mono
#print axioms BoundaryAtlas.b26_lambda_one_no_floor
#print axioms BoundaryAtlas.b27_no_balanced_growth
#print axioms BoundaryAtlas.b28_clearing_iff
#print axioms BoundaryAtlas.b29_round_trip
#print axioms BoundaryAtlas.b30_no_monopoly_optimum
#print axioms BoundaryAtlas.b31_grant_no_free_price
#print axioms BoundaryAtlas.b32_provider_loss_pos
#print axioms BoundaryAtlas.b33_funding_gap
#print axioms BoundaryAtlas.b34_example_gap
#print axioms BoundaryAtlas.b35_reserve_sharp
#print axioms BoundaryAtlas.b36_run_incentive
#print axioms BoundaryAtlas.b37_full_run_fails
#print axioms BoundaryAtlas.b38_example_run
#print axioms BoundaryAtlas.b39_reserve_drains
#print axioms BoundaryAtlas.b40_srate_injective
#print axioms BoundaryAtlas.b41_proportional_not_crra
#print axioms BoundaryAtlas.b42_crra_not_log
#print axioms BoundaryAtlas.b43_beta_one_no_bounded
#print axioms BoundaryAtlas.b44_beta_ge_one_not_unique
#print axioms BoundaryAtlas.b45_unbounded_no_bounded
#print axioms BoundaryAtlas.b46_unbounded_not_summable
#print axioms BoundaryAtlas.b47_bubble_unbounded
#print axioms BoundaryAtlas.b48_no_bubble
#print axioms BoundaryAtlas.b49_constant_not_priced
#print axioms BoundaryAtlas.b50_euler_path_not_tvc
#print axioms BoundaryAtlas.b51_fiat_zero
#print axioms BoundaryAtlas.b52_les_two_equilibria
