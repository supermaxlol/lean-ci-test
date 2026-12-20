/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import BalancedGrowthPath
import DerivedOutput

/-!
# The canonical productive-ownership economy (Stage 1024)

Stages 984-1023 state their results with long lists of primitives and hypotheses. This stage
bundles them into one object, so that every earlier theorem applies to one economy.

**The object** (`ProductiveOwnershipEconomy I`). A finite set `I` of household types, and

* for each type `i`: mass `μ_i`, leisure weight `φ_i`, non-labour income `m_i` used in the hours
  decision, saving fraction `κ_i`; a designated type `i0` that lives on wages alone;
* technology: total factor productivity `A` and capital share `α`, output `A K^α L^(1-α)`;
* depreciation `δ`, aggregate saving share `s`, the fraction `λ` of new units sold for money
  (the fraction `1 - λ` is granted equally), and the growth rate `g` of labour-augmenting
  technology;
* the start: capital `K0` and the ownership split `x0`.

**Standing hypotheses** (`Valid`). Stage 1006's `LabourCorners.Hyp` (`μ ≥ 0`, `m ≥ 0`, `φ > 0`,
`0 < α < 1`, `A > 0`, `m_{i0} = 0`, `μ_{i0} > 0`), `κ > 0`, `0 < δ < 1`, `0 < s < 1`,
`0 ≤ λ ≤ 1`, `1 + g > 0`, `δ + g > 0`, `K0 > 0`, and `x0` on the simplex. The condition
`λ < 1`, which convergence and the ownership floor need, is a separate hypothesis wherever it
is used, because `λ = 1` is the only transfer-free case (Stage 1013) and is kept inside the
valid economies.

**Names for the earlier objects.** `Equilibrium` is Stage 1021's `InfEq`, `Finite T` is Stage
1014's `FiniteEq`, `Stationary` is Stage 1015's `IsStationary`, `GrowthEquilibrium` is Stage
1022's `GrowthEq`, `DetrendedStationary` is `IsStationary` of the detrended economy. The
constructed path of Stage 1014 is `capital`, `labour`, `wagePath`, `rentPath`, `issuePath`,
`hoursPath`, `sharesPath`. `derivedOutput K` is Stage 1018's `Yd`.

**Interface theorems.** Each projects `Valid` to the hypotheses of one earlier module.

* `Valid.hyp`: Stage 1006's `LabourCorners.Hyp` (used by Stages 1006-1023). `Valid.nonempty`:
  there is at least one household type.
* `Valid.labour_start`: `Hyp` and `K0 > 0`, the inputs of Stages 1007-1009 and 1018.
* `Valid.manySaver`, `Valid.gamma_star_pos`: the hypotheses of the many-saver results of Stages
  984-994 (`γ > 0`, `0 ≤ λ ≤ 1`, `κ > 0`, start on the simplex), at the stationary issuance rate
  `γ* = δ / (1 - δ)`. `Valid.manySaver_fixed`: Stage 961's unique stationary split at `γ*`.
* `Valid.ramsey_tech`, `Valid.sstar_mem`: the technology hypotheses of the Ramsey Stages
  995-1002 (`0 < α < 1`, `A > 0`, `0 < δ ≤ 1`), and `0 < s* < 1` for every `β ∈ (0, 1)`.
* `Valid.finite`, `Valid.finite_exists_unique`: Stage 1014's `path_eq` and `exists_unique`.
* `Valid.stationary_exists_unique`: Stage 1015's `exists_unique` (needs `λ < 1`).
* `Valid.equilibrium`, `Valid.exists_unique`, `Valid.unique`: Stage 1021's `path_infEq`,
  `exists_unique`, `unique`.
* `Valid.growth`: the hypotheses of Stage 1022 (`s' > 0`, `0 < δ' < 1`).
  `Valid.growth_path`, `Valid.growth_unique`: Stage 1022's `growth_path`, `growth_unique`.
* `Valid.capital_pos`, `Valid.labour_spec`, `Valid.issue_pos`, `Valid.wage_pos`: positivity of
  the constructed path (Stage 1014).
* `Valid.derived_pos`: derived output is positive at positive capital (Stage 1018).

Status: **PROVED** (definitions and projections). Nothing new about the economy is proved here.

**Not claimed here.** That the primitives are derived from anything: `κ_i`, `m_i` and `s` are
given numbers. `Valid` does not make saving optimal and does not put dividend income into the
hours decision.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

/-- The canonical productive-ownership economy: primitives only. -/
structure ProductiveOwnershipEconomy (I : Type*) [Fintype I] where
  /-- Mass of each household type. -/
  μ : I → ℝ
  /-- Leisure weight of each type. -/
  φ : I → ℝ
  /-- Non-labour income used in the hours decision. -/
  m : I → ℝ
  /-- Saving fraction of each type. -/
  κ : I → ℝ
  /-- A type that lives on wages alone. -/
  i0 : I
  /-- Total factor productivity. -/
  A : ℝ
  /-- Capital share. -/
  α : ℝ
  /-- Depreciation. -/
  δ : ℝ
  /-- Aggregate saving share. -/
  s : ℝ
  /-- Fraction of new units sold for money. -/
  lam : ℝ
  /-- Growth rate of labour-augmenting technology. -/
  g : ℝ
  /-- Initial capital. -/
  K0 : ℝ
  /-- Initial ownership split. -/
  x0 : I → ℝ

namespace ProductiveOwnershipEconomy
open VotedOwnership ConstrainedShares FactorPrices LabourCorners LabourTransition
  LabourConverge IntegratedFinite IntegratedStationary InfiniteEquilibrium BalancedGrowthPath

variable {I : Type*} [Fintype I] (e : ProductiveOwnershipEconomy I)

/-- The standing hypotheses. -/
structure Valid : Prop where
  hμ : ∀ i, 0 ≤ e.μ i
  hm : ∀ i, 0 ≤ e.m i
  hφ : ∀ i, 0 < e.φ i
  hκ : ∀ i, 0 < e.κ i
  hα : 0 < e.α
  hα1 : e.α < 1
  hA : 0 < e.A
  hm0 : e.m e.i0 = 0
  hμ0 : 0 < e.μ e.i0
  hδ : 0 < e.δ
  hδ1 : e.δ < 1
  hs : 0 < e.s
  hs1 : e.s < 1
  hl0 : 0 ≤ e.lam
  hl1 : e.lam ≤ 1
  hg : 0 < 1 + e.g
  hdg : 0 < e.δ + e.g
  hK0 : 0 < e.K0
  hx0 : Simplex e.x0

/-! ## Names for the earlier objects -/

/-- Stage 1021's infinite-horizon equilibrium of the economy. -/
abbrev Equilibrium (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) : Prop :=
  InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam K L w r γ ℓ x

/-- Stage 1014's equilibrium over the dates `0, …, T`. -/
abbrev Finite (T : ℕ) (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) : Prop :=
  FiniteEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam T K L w r γ ℓ x

/-- Stage 1015's stationary equilibrium. -/
abbrev Stationary (K L w r γ : ℝ) (ℓ x : I → ℝ) : Prop :=
  IsStationary e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam K L w r γ ℓ x

/-- Stage 1022's equilibrium with technology `(1 + g)^t`. -/
abbrev GrowthEquilibrium (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) : Prop :=
  GrowthEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam e.g K L w r γ ℓ x

/-- A stationary state of the detrended economy (saving `s/(1+g)`, depreciation
`(δ+g)/(1+g)`). -/
abbrev DetrendedStationary (k L w r γ : ℝ) (ℓ x : I → ℝ) : Prop :=
  IsStationary e.μ e.m e.φ e.κ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.lam k L w r γ ℓ x

/-- Stage 1014's constructed path from `(K0, x0)`. -/
abbrev capital : ℕ → ℝ := Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev labour : ℕ → ℝ := Lp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev wagePath : ℕ → ℝ := wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev rentPath : ℕ → ℝ := rp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev issuePath : ℕ → ℝ := γp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev hoursPath : ℕ → I → ℝ := ℓp e.μ e.m e.φ e.A e.α e.s e.δ e.K0
abbrev sharesPath : ℕ → I → ℝ := xp e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam e.K0 e.x0

/-- Equilibrium labour at capital `K` (Stage 1007). -/
abbrev labourAt (K : ℝ) : ℝ := Leq e.μ e.m e.φ e.A e.α K

/-- Output derived from technology and equilibrium labour (Stage 1018). -/
abbrev derivedOutput (K : ℝ) : ℝ := DerivedOutput.Yd e.μ e.m e.φ e.A e.α K

/-! ## Interface theorems -/

variable {e}

namespace Valid

/-- **Stage 1006's standing hypotheses.** -/
theorem hyp (V : e.Valid) : Hyp e.μ e.m e.φ e.A e.α e.i0 :=
  ⟨V.hμ, V.hm, V.hφ, V.hα, V.hα1, V.hA, V.hm0, V.hμ0⟩

theorem nonempty (_ : e.Valid) : Nonempty I := ⟨e.i0⟩

/-- **The inputs of the labour and transition stages (1007-1009, 1018).** -/
theorem labour_start (V : e.Valid) : Hyp e.μ e.m e.φ e.A e.α e.i0 ∧ 0 < e.K0 :=
  ⟨V.hyp, V.hK0⟩

theorem gamma_star_pos (V : e.Valid) : 0 < e.δ / (1 - e.δ) :=
  IntegratedStationary.gamma_star_pos e.δ V.hδ V.hδ1

/-- **The many-saver hypotheses (Stages 984-994) at the stationary issuance rate.** -/
theorem manySaver (V : e.Valid) :
    0 < e.δ / (1 - e.δ) ∧ 0 ≤ e.lam ∧ e.lam ≤ 1 ∧ (∀ i, 0 < e.κ i) ∧ Simplex e.x0 :=
  ⟨V.gamma_star_pos, V.hl0, V.hl1, V.hκ, V.hx0⟩

/-- **The stationary split of the many-saver map at `γ*` exists and is unique (Stage 961).** -/
theorem manySaver_fixed (V : e.Valid) (hl : e.lam < 1) :
    ∃! y : I → ℝ, Simplex y ∧ stepK (e.δ / (1 - e.δ)) e.lam e.κ y = y :=
  haveI := V.nonempty
  ManySaverInvariant.exists_unique_fixed _ _ _ V.gamma_star_pos V.hl0 hl V.hκ

/-- **The technology hypotheses of the Ramsey stages (995-1002).** -/
theorem ramsey_tech (V : e.Valid) :
    0 < e.α ∧ e.α < 1 ∧ 0 < e.A ∧ 0 < e.δ ∧ e.δ ≤ 1 :=
  ⟨V.hα, V.hα1, V.hA, V.hδ, V.hδ1.le⟩

/-- **The patient saving share lies in `(0, 1)`.** -/
theorem sstar_mem (V : e.Valid) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    0 < sstar e.α β e.δ ∧ sstar e.α β e.δ < 1 :=
  ⟨sstar_pos V.hα hβ hβ1 V.hδ, sstar_lt_one V.hα1 hβ hβ1 V.hδ⟩

/-- **The hypotheses of Stage 1022 (the detrended economy is a valid Stage 1021 economy).** -/
theorem growth (V : e.Valid) :
    0 < sg e.s e.g ∧ 0 < dg e.δ e.g ∧ dg e.δ e.g < 1 :=
  ⟨sg_pos V.hs V.hg, dg_pos V.hdg V.hg, dg_lt_one V.hδ1 V.hg⟩

/-! ### The constructed path -/

theorem capital_pos (V : e.Valid) (t : ℕ) : 0 < e.capital t :=
  Kp_pos V.hyp V.hs V.hδ V.hδ1.le V.hK0 t

theorem labour_spec (V : e.Valid) (t : ℕ) :
    0 < e.labour t ∧ e.labour t = e.labourAt (e.capital t) :=
  ⟨(Lp_spec V.hyp V.hs V.hδ V.hδ1.le V.hK0 t).1, rfl⟩

theorem issue_pos (V : e.Valid) (t : ℕ) : 0 < e.issuePath t :=
  γp_pos V.hyp V.hs V.hδ V.hδ1 V.hK0 t

theorem wage_pos (V : e.Valid) (t : ℕ) : 0 < e.wagePath t :=
  wp_pos V.hyp V.hs V.hδ V.hδ1.le V.hK0 t

/-- **Stage 1014's `path_eq`: the constructed path is an equilibrium over every horizon.** -/
theorem finite (V : e.Valid) (T : ℕ) :
    e.Finite T e.capital e.labour e.wagePath e.rentPath e.issuePath e.hoursPath e.sharesPath :=
  haveI := V.nonempty
  path_eq V.hyp V.hs V.hδ V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0 T

/-- **Stage 1014's `exists_unique`.** -/
theorem finite_exists_unique (V : e.Valid) (T : ℕ) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ, e.Finite T K L w r γ ℓ x ∧ K 0 = e.K0 ∧
      x 0 = e.x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Finite T K L w r γ ℓ x → K 0 = e.K0 →
      x 0 = e.x0 → ∀ t ≤ T, K t = e.capital t ∧ L t = e.labour t ∧ x t = e.sharesPath t :=
  haveI := V.nonempty
  IntegratedFinite.exists_unique V.hyp V.hs V.hδ V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0 T

/-- **Stage 1015's `exists_unique`: one stationary equilibrium.** -/
theorem stationary_exists_unique (V : e.Valid) (hl : e.lam < 1) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' :=
  haveI := V.nonempty
  IntegratedStationary.exists_unique V.hyp V.hs V.hδ V.hδ1 V.hl0 hl V.hκ

/-- **Stage 1021's `path_infEq`: the constructed path is an infinite-horizon equilibrium.** -/
theorem equilibrium (V : e.Valid) :
    e.Equilibrium e.capital e.labour e.wagePath e.rentPath e.issuePath e.hoursPath
      e.sharesPath :=
  haveI := V.nonempty
  path_infEq V.hyp V.hs V.hδ V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0

/-- **Stage 1021's `exists_unique`.** -/
theorem exists_unique (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' :=
  haveI := V.nonempty
  InfiniteEquilibrium.exists_unique V.hyp V.hs V.hδ V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0

/-- **Stage 1021's `unique`: an equilibrium from `(K0, x0)` is the constructed path.** -/
theorem unique (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) (hK : K 0 = e.K0) (hx : x 0 = e.x0) :
    K = e.capital ∧ L = e.labour ∧ w = e.wagePath ∧ r = e.rentPath ∧ γ = e.issuePath ∧
      ℓ = e.hoursPath ∧ x = e.sharesPath :=
  InfiniteEquilibrium.unique V.hyp V.hδ1 E hK hx

/-- **Stage 1022's `growth_path`: the growth equilibrium from `(K0, x0)`.** -/
theorem growth_path (V : e.Valid) :
    e.GrowthEquilibrium (fun t => tech e.g t * Kp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g)
        e.K0 t)
      (Lp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0)
      (fun t => tech e.g t * wp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 t)
      (rp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0)
      (γp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0)
      (ℓp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0)
      (xp e.μ e.m e.φ e.κ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.lam e.K0 e.x0) :=
  haveI := V.nonempty
  BalancedGrowthPath.growth_path V.hyp V.hs V.hg V.hdg V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0

/-- **Stage 1022's `growth_unique`.** -/
theorem growth_unique (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (G : e.GrowthEquilibrium K L w r γ ℓ x) (hK : K 0 = e.K0) (hx : x 0 = e.x0) :
    K = (fun t => tech e.g t * Kp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 t) ∧
      L = Lp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      w = (fun t => tech e.g t * wp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 t) ∧
      r = rp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      γ = γp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      ℓ = ℓp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      x = xp e.μ e.m e.φ e.κ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.lam e.K0 e.x0 :=
  BalancedGrowthPath.growth_unique V.hyp V.hg V.hδ1 G hK hx

/-- **Derived output is positive at positive capital (Stage 1018).** -/
theorem derived_pos (V : e.Valid) {K : ℝ} (hK : 0 < K) : 0 < e.derivedOutput K :=
  DerivedOutput.Yd_pos V.hyp hK

end Valid

end ProductiveOwnershipEconomy

#print axioms ProductiveOwnershipEconomy.Valid.hyp
#print axioms ProductiveOwnershipEconomy.Valid.nonempty
#print axioms ProductiveOwnershipEconomy.Valid.labour_start
#print axioms ProductiveOwnershipEconomy.Valid.gamma_star_pos
#print axioms ProductiveOwnershipEconomy.Valid.manySaver
#print axioms ProductiveOwnershipEconomy.Valid.manySaver_fixed
#print axioms ProductiveOwnershipEconomy.Valid.ramsey_tech
#print axioms ProductiveOwnershipEconomy.Valid.sstar_mem
#print axioms ProductiveOwnershipEconomy.Valid.growth
#print axioms ProductiveOwnershipEconomy.Valid.capital_pos
#print axioms ProductiveOwnershipEconomy.Valid.labour_spec
#print axioms ProductiveOwnershipEconomy.Valid.issue_pos
#print axioms ProductiveOwnershipEconomy.Valid.wage_pos
#print axioms ProductiveOwnershipEconomy.Valid.finite
#print axioms ProductiveOwnershipEconomy.Valid.finite_exists_unique
#print axioms ProductiveOwnershipEconomy.Valid.stationary_exists_unique
#print axioms ProductiveOwnershipEconomy.Valid.equilibrium
#print axioms ProductiveOwnershipEconomy.Valid.exists_unique
#print axioms ProductiveOwnershipEconomy.Valid.unique
#print axioms ProductiveOwnershipEconomy.Valid.growth_path
#print axioms ProductiveOwnershipEconomy.Valid.growth_unique
#print axioms ProductiveOwnershipEconomy.Valid.derived_pos
