/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryOwnershipEquilibrium

/-!
# StationaryReproductiveEquilibrium (Stage 1593)

TEER roadmap 1517--1616, Stage 1593: `StationaryReproductiveEquilibrium`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `stationary_reproductive_equilibrium` is wired directly to the audit-named existing
theorem `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` (imported from `StationaryOwnershipEquilibrium`): it applies that theorem to
the same objects and derives the first conjuncts of the existence statement. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `stationaryMargin`, `stationaryMargin_below_required_NEGATIVE`, `stationary_reproductive_equilibrium`, `witness_concrete`.

**Supplied:** the hypotheses of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `StationaryOwnershipEquilibrium`: `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, applied in `stationary_reproductive_equilibrium`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace StationaryReproductiveEquilibrium

/-- Stage margin: stationary capacity available over capacity required. -/
def stationaryMargin (available required : ℝ) : ℝ := available - required

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem stationaryMargin_below_required_NEGATIVE :
    stationaryMargin 3 10 = -7 ∧ stationaryMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ stationaryMargin 3 10 := by
  unfold stationaryMargin
  norm_num

/-- Headline bridge/interface corollary: applies `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem stationary_reproductive_equilibrium {G : Type*} {I : Type*} [inst : Fintype G] [inst_1 : Fintype I] [inst2 : Nonempty I] {A : G → G → ℝ} {β π : ℝ} {w : ℝ} {l : G → ℝ} {cb : G → ℝ} {L θ₀ : I → ℝ} (h1 : (∀ (g j : G), 0 ≤ A g j)) (h2 : SelfReproduction.Productive A) (h3 : 0 < β) (h4 : β < 1) (h5 : β * (1 + π) = 1) (h6 : (SelfReproduction.Productive (flip ((1 + π) • A)))) (h7 : 0 < w) (h8 : (∀ (j : G), 0 < l j)) (h9 : (∀ (g : G), 0 ≤ cb g)) (h10 : 0 < ∑ g, cb g) (h11 : (∀ (i : I), 0 < L i)) (h12 : (∀ (i : I), 0 ≤ θ₀ i)) (h13 : ∑ i, θ₀ i = 1) :
    ∃ (p x : G → ℝ) (_Z K P : ℝ) (_zs : I → ℝ), K = ∑ j, SelfReproduction.vecMul p A j * x j ∧ P = ∑ g, p g * cb g ∧ (∀ (j : G), 0 ≤ p j) ∧ 0 < P ∧ 0 ≤ K := by
  obtain ⟨p, x, _Z, K, P, _zs, hK, hP, hp, _hprice, hPpos, hKnn, _rest⟩ := @StationaryOwnershipEquilibrium.stationary_ownership_equilibrium G I inst inst_1 inst2 A h1 h2 β π h3 h4 h5 h6 w h7 l h8 cb h9 h10 L θ₀ h11 h12 h13
  exact ⟨p, x, _Z, K, P, _zs, hK, hP, hp, hPpos, hKnn⟩
theorem witness_concrete :
    stationaryMargin 12 5 = 7 ∧ 0 ≤ stationaryMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold stationaryMargin
  norm_num

end StationaryReproductiveEquilibrium

#print axioms StationaryReproductiveEquilibrium.stationaryMargin
#print axioms StationaryReproductiveEquilibrium.stationaryMargin_below_required_NEGATIVE
#print axioms StationaryReproductiveEquilibrium.stationary_reproductive_equilibrium
#print axioms StationaryReproductiveEquilibrium.witness_concrete
