/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductiveOwnershipEconomy
import IntegratedWelfare

/-!
# Main dynamic equilibrium existence theorem (Stage 1025)

Setting: a valid economy `e` of Stage 1024 (household types with `μ, φ, m, κ`, technology
`A, α`, depreciation `δ`, saving share `s`, sold fraction `λ`, technology growth `g`, start
`(K0, x0)`). Write `n` for the number of household types and `γ* = δ / (1 - δ)`.

This stage proves nothing new. It collects Stages 1014-1022 into one statement about one
object.

**Components.**

* `exists_unique`: from `(K0, x0)` there is exactly one infinite-horizon dynamic equilibrium,
  and it is Stage 1014's constructed path (Stage 1021). Holds for `0 ≤ λ ≤ 1`.
* `stationary`: there is exactly one stationary equilibrium, with issuance rate `γ*`
  (Stage 1015). Needs `λ < 1`.
* `converges`: every infinite-horizon equilibrium, from any start, converges to it in capital,
  labour, the wage, the rent, the issuance rate and every ownership share (Stages 1016, 1021).
  Needs `λ < 1`. This is the global convergence proved in Stage 1016 for this economy; nothing
  beyond it is assumed.
* `derived`: in every equilibrium, labour at each date is the within-period labour equilibrium
  at that date's capital, hours are the optimal hours at the wage, output is the derived output
  `A K^α (Leq K)^(1-α)` of Stage 1018, it is positive, and wages plus rents exhaust it.
* `floor`: in every equilibrium with `λ < 1`, from date one every share is at least
  `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1})) > 0` (Stage 1013), and the stationary shares are at least
  `(1 - λ) δ / n` (Stage 1017).
* `balanced`: with technology `(1 + g)^t`, a balanced growth path exists, with issuance rate
  `(δ + g) / (1 - δ)` and output growing at rate `g`, and every growth equilibrium converges to
  it, with capital growing at the factor `1 + g` in the limit (Stage 1022). Needs `λ < 1`.
* `patient_limit`: if `s = s*` for a discount factor `β`, the limit intensity is the patient
  Ramsey intensity and the limit gross return on ownership is `1/β` (Stage 1021).

**The theorem.** `main` is the conjunction of `exists_unique`, `stationary`, `converges`,
`derived`, `floor` and `balanced`, for a valid economy with `λ < 1`.

* `main_witness`: one concrete two-type economy with `lam = 1 / 2 < 1` meets every
  hypothesis. The full conclusion of `main` holds for it.
* `main_NEGATIVE_hK0`: the same economy with `K0 = 0` meets every other hypothesis.
  No equilibrium starts there. So `hK0` cannot be dropped.

Status: **PARTIAL.** Every component is **PROVED** for the economy of Stage 1024. That economy
has a constant saving share `s` and given fractions `κ_i`, and the hours decision uses the given
incomes `m_i`. These are the two places where the theorem is partial.

**Not claimed here (OPEN).** That `s` and `κ_i` come from the households' intertemporal
problems: the fixed point that makes the saving rule consistent with equilibrium prices is not
built (Stages 1011, 1014, 1021). The hours decision with dividend income. Growth set by saving:
the long-run rate is the given `g` (Stage 1022, NEGATIVE for this technology). For `λ = 1` the
stationary split is not unique and no floor holds (Stages 1016, 1023, NEGATIVE).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace MainExistence
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourCorners LabourConverge
  EnterpriseInvest IntegratedFinite IntegratedStationary InfiniteEquilibrium BalancedGrowthPath
  ManySaverReduce ProductiveOwnershipEconomy DepreciationGolden

variable {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}

/-- **Existence and uniqueness of the infinite-horizon dynamic equilibrium from `(K0, x0)`.** -/
theorem exists_unique (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' :=
  V.exists_unique

/-- **One stationary equilibrium, with issuance rate `γ* = δ / (1 - δ)`.** -/
theorem stationary (V : e.Valid) (hl : e.lam < 1) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' := by
  obtain ⟨⟨K, L, w, r, γ, ℓ, x, S⟩, hU⟩ := V.stationary_exists_unique hl
  exact ⟨⟨K, L, w, r, γ, ℓ, x, S, gamma_eq V.hδ1 S⟩, hU⟩

/-- **Global convergence: every equilibrium tends to the stationary equilibrium.** -/
theorem converges (V : e.Valid) (hl : e.lam < 1) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) :
    Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
      Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 (e.δ / (1 - e.δ))) ∧
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i)) := by
  have := V.nonempty
  rw [← gamma_eq V.hδ1 S]
  exact InfiniteEquilibrium.converges V.hyp V.hs V.hδ V.hδ1 V.hl0 hl V.hκ S E

/-- **Output is derived from technology and equilibrium labour, at every date.** -/
theorem derived (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    L t = e.labourAt (K t) ∧ (∀ i, ℓ t i = lopt (w t) (e.m i) (e.φ i)) ∧
      output e.A e.α (K t) (L t) = e.derivedOutput (K t) ∧ 0 < e.derivedOutput (K t) ∧
      w t * L t + r t * K t = e.derivedOutput (K t) := by
  have hL := labour_eq V.hyp E t
  refine ⟨hL, hours_eq V.hyp E t, by rw [hL]; rfl, V.derived_pos (E.K_pos t), ?_⟩
  rw [E.wage_eq t, E.rent_eq t, hL]
  exact DerivedOutput.Yd_euler V.hyp (E.K_pos t)

/-- In an equilibrium the issuance rate is positive at every date. -/
theorem issue_pos (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) : 0 < γ t :=
  IntegratedFinite.rate_pos V.hyp V.hs V.hδ1 (iff_finite.1 E (t + 1)) (Nat.lt_succ_self t)

/-- **Every ownership share stays above a positive floor when `λ < 1`.** -/
theorem floor (V : e.Valid) (hl : e.lam < 1) :
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t i,
      cc I (γ t) e.lam / (1 + γ t) ≤ x (t + 1) i ∧ 0 < cc I (γ t) e.lam / (1 + γ t)) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs → ∀ i,
      (1 - e.lam) * e.δ / (Fintype.card I : ℝ) ≤ xs i ∧
        0 < (1 - e.lam) * e.δ / (Fintype.card I : ℝ) := by
  have := V.nonempty
  refine ⟨fun K L w r γ ℓ x E t i => ⟨?_, ?_⟩, fun Ks Ls ws rs γs ℓs xs S i =>
    ⟨IntegratedWelfare.share_floor V.hδ V.hδ1 V.hl0 hl V.hκ S i,
      div_pos (mul_pos (by linarith) V.hδ) card_pos_real⟩⟩
  · rw [E.shares t]
    exact ManySaverInvariant.step_floor _ _ _ _ (issue_pos V E t).le V.hl0 V.hκ (E.simplex t) i
  · have hγ := issue_pos V E t
    exact div_pos (cc_pos _ _ hγ hl) (by linarith)

/-- **Balanced growth under technology `(1 + g)^t`.** -/
theorem balanced (V : e.Valid) (hl : e.lam < 1) :
    (∃ ks Ls ws rs γs : ℝ, ∃ ℓs xs : I → ℝ,
      e.DetrendedStationary ks Ls ws rs γs ℓs xs ∧
      e.GrowthEquilibrium (fun t => ks * tech e.g t) (fun _ => Ls) (fun t => ws * tech e.g t)
        (fun _ => rs) (fun _ => γs) (fun _ => ℓs) (fun _ => xs) ∧
      γs = (e.δ + e.g) / (1 - e.δ) ∧
      ∀ t, output e.A e.α (ks * tech e.g t) (tech e.g t * Ls) =
        output e.A e.α ks Ls * tech e.g t) ∧
    ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.DetrendedStationary ks Ls ws rs γs ℓs xs →
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.GrowthEquilibrium K L w r γ ℓ x →
      Tendsto (fun t => K t / tech e.g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
      Tendsto (fun t => w t / tech e.g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
      Tendsto γ atTop (𝓝 ((e.δ + e.g) / (1 - e.δ))) ∧
      (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
      Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + e.g)) := by
  have := V.nonempty
  exact ⟨bgp_exists V.hyp V.hs V.hg V.hdg V.hδ1 V.hl0 hl V.hκ,
    fun _ _ _ _ _ _ _ S _ _ _ _ _ _ _ G =>
      converge_growth V.hyp V.hs V.hg V.hdg V.hδ1 V.hl0 hl V.hκ S G⟩

/-- **With the patient saving share, the limit is the patient Ramsey intensity.** -/
theorem patient_limit (V : e.Valid) (hl : e.lam < 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hsβ : e.s = sstar e.α β e.δ) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) :
    Tendsto (fun t => K t / L t) atTop (𝓝 (kstar_d e.α e.A β e.δ)) ∧
      Tendsto (fun t => β * (1 - e.δ + r t)) atTop (𝓝 1) := by
  have := V.nonempty
  have S' : IsStationary e.μ e.m e.φ e.κ e.A e.α (sstar e.α β e.δ) e.δ e.lam Ks Ls ws rs γs ℓs
      xs := hsβ ▸ S
  have E' : InfEq e.μ e.m e.φ e.κ e.A e.α (sstar e.α β e.δ) e.δ e.lam K L w r γ ℓ x := hsβ ▸ E
  exact ramsey_limit V.hyp hβ hβ1 V.hδ V.hδ1 V.hl0 hl V.hκ S' E'

/-- **Main theorem.** For a valid productive-ownership economy with `λ < 1`: a unique
infinite-horizon dynamic equilibrium from `(K0, x0)`; a unique stationary equilibrium; global
convergence of every equilibrium to it; output derived from technology and labour at every date;
a positive floor under every ownership share; and a balanced growth path at rate `g` that
attracts every growth equilibrium. Saving is the constant share `s`, the fractions `κ_i` and the
incomes `m_i` are given. -/
theorem main (V : e.Valid) (hl : e.lam < 1) :
    -- (1) existence and uniqueness of the dynamic equilibrium
    ((∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x') ∧
    -- (2) the unique stationary equilibrium
    ((∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x') ∧
    -- (3) global convergence
    (∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs →
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x →
      Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
      Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 (e.δ / (1 - e.δ))) ∧
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
    -- (4) output derived from technology and labour
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t,
      L t = e.labourAt (K t) ∧ (∀ i, ℓ t i = lopt (w t) (e.m i) (e.φ i)) ∧
      output e.A e.α (K t) (L t) = e.derivedOutput (K t) ∧ 0 < e.derivedOutput (K t) ∧
      w t * L t + r t * K t = e.derivedOutput (K t)) ∧
    -- (5) the ownership floor
    ((∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t i,
      cc I (γ t) e.lam / (1 + γ t) ≤ x (t + 1) i ∧ 0 < cc I (γ t) e.lam / (1 + γ t)) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs → ∀ i,
      (1 - e.lam) * e.δ / (Fintype.card I : ℝ) ≤ xs i ∧
        0 < (1 - e.lam) * e.δ / (Fintype.card I : ℝ)) ∧
    -- (6) balanced growth
    ((∃ ks Ls ws rs γs : ℝ, ∃ ℓs xs : I → ℝ,
      e.DetrendedStationary ks Ls ws rs γs ℓs xs ∧
      e.GrowthEquilibrium (fun t => ks * tech e.g t) (fun _ => Ls) (fun t => ws * tech e.g t)
        (fun _ => rs) (fun _ => γs) (fun _ => ℓs) (fun _ => xs) ∧
      γs = (e.δ + e.g) / (1 - e.δ) ∧
      ∀ t, output e.A e.α (ks * tech e.g t) (tech e.g t * Ls) =
        output e.A e.α ks Ls * tech e.g t) ∧
    ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.DetrendedStationary ks Ls ws rs γs ℓs xs →
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.GrowthEquilibrium K L w r γ ℓ x →
      Tendsto (fun t => K t / tech e.g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
      Tendsto (fun t => w t / tech e.g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
      Tendsto γ atTop (𝓝 ((e.δ + e.g) / (1 - e.δ))) ∧
      (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
      Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + e.g))) :=
  ⟨exists_unique V, stationary V hl,
    fun _ _ _ _ _ _ _ S _ _ _ _ _ _ _ E => converges V hl S E,
    fun _ _ _ _ _ _ _ E t => derived V E t, floor V hl, balanced V hl⟩

/-- The concrete two-type economy for the witness. It has distinct saving
fractions, one wage-only type and `lam = 1 / 2 < 1`. -/
noncomputable def witnessEcon : ProductiveOwnershipEconomy (Fin 2) where
  μ := ![1, 1]
  φ := ![1, 2]
  m := ![0, 1]
  κ := ![1, 2]
  i0 := 0
  A := 2
  α := 1 / 2
  δ := 1 / 4
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := ![1 / 2, 1 / 2]

theorem witnessEcon_valid : witnessEcon.Valid where
  hμ := by intro i; fin_cases i <;> norm_num [witnessEcon]
  hm := by intro i; fin_cases i <;> norm_num [witnessEcon]
  hφ := by intro i; fin_cases i <;> norm_num [witnessEcon]
  hκ := by intro i; fin_cases i <;> norm_num [witnessEcon]
  hα := by norm_num [witnessEcon]
  hα1 := by norm_num [witnessEcon]
  hA := by norm_num [witnessEcon]
  hm0 := by norm_num [witnessEcon]
  hμ0 := by norm_num [witnessEcon]
  hδ := by norm_num [witnessEcon]
  hδ1 := by norm_num [witnessEcon]
  hs := by norm_num [witnessEcon]
  hs1 := by norm_num [witnessEcon]
  hl0 := by norm_num [witnessEcon]
  hl1 := by norm_num [witnessEcon]
  hg := by norm_num [witnessEcon]
  hdg := by norm_num [witnessEcon]
  hK0 := by norm_num [witnessEcon]
  hx0 := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [witnessEcon]
    · norm_num [witnessEcon, Fin.sum_univ_two]

/-- **Witness for `main`.** One concrete economy satisfies every hypothesis,
with `lam = 1 / 2 < 1`. The full conclusion of `main` holds for it. The proof
applies `main` by name. -/
theorem main_witness :
    ∃ e : ProductiveOwnershipEconomy (Fin 2),
      e.Valid ∧ e.lam = 1 / 2 ∧ e.lam < 1 ∧ e.κ 0 < e.κ 1 ∧ 0 < e.m 1 ∧
      e.m e.i0 = 0 ∧ 0 < e.K0 ∧
      ((∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → Fin 2 → ℝ,
        e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
      ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → Fin 2 → ℝ,
        e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
        e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
          K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x') ∧
      ((∃ K L w r γ : ℝ, ∃ ℓ x : Fin 2 → ℝ,
          e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
      ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : Fin 2 → ℝ,
        e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
          K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x') ∧
      (∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : Fin 2 → ℝ,
        e.Stationary Ks Ls ws rs γs ℓs xs →
      ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → Fin 2 → ℝ, e.Equilibrium K L w r γ ℓ x →
        Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
        Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 (e.δ / (1 - e.δ))) ∧
        ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
      (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → Fin 2 → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t,
        L t = e.labourAt (K t) ∧ (∀ i, ℓ t i = lopt (w t) (e.m i) (e.φ i)) ∧
        output e.A e.α (K t) (L t) = e.derivedOutput (K t) ∧ 0 < e.derivedOutput (K t) ∧
        w t * L t + r t * K t = e.derivedOutput (K t)) ∧
      ((∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → Fin 2 → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t i,
        cc (Fin 2) (γ t) e.lam / (1 + γ t) ≤ x (t + 1) i ∧
          0 < cc (Fin 2) (γ t) e.lam / (1 + γ t)) ∧
      ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : Fin 2 → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs → ∀ i,
        (1 - e.lam) * e.δ / (Fintype.card (Fin 2) : ℝ) ≤ xs i ∧
          0 < (1 - e.lam) * e.δ / (Fintype.card (Fin 2) : ℝ)) ∧
      ((∃ ks Ls ws rs γs : ℝ, ∃ ℓs xs : Fin 2 → ℝ,
        e.DetrendedStationary ks Ls ws rs γs ℓs xs ∧
        e.GrowthEquilibrium (fun t => ks * tech e.g t) (fun _ => Ls)
          (fun t => ws * tech e.g t) (fun _ => rs) (fun _ => γs) (fun _ => ℓs)
          (fun _ => xs) ∧
        γs = (e.δ + e.g) / (1 - e.δ) ∧
        ∀ t, output e.A e.α (ks * tech e.g t) (tech e.g t * Ls) =
          output e.A e.α ks Ls * tech e.g t) ∧
      ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : Fin 2 → ℝ, e.DetrendedStationary ks Ls ws rs γs ℓs xs →
      ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → Fin 2 → ℝ, e.GrowthEquilibrium K L w r γ ℓ x →
        Tendsto (fun t => K t / tech e.g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
        Tendsto (fun t => w t / tech e.g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
        Tendsto γ atTop (𝓝 ((e.δ + e.g) / (1 - e.δ))) ∧
        (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
        Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + e.g))) :=
  ⟨witnessEcon, witnessEcon_valid, by norm_num [witnessEcon],
    by norm_num [witnessEcon], by norm_num [witnessEcon], by norm_num [witnessEcon],
    by norm_num [witnessEcon], by norm_num [witnessEcon],
    main witnessEcon_valid (by norm_num [witnessEcon])⟩

/-- **NEGATIVE for `main`, dropping `hK0`.** The same economy with `K0 = 0`.
Every other `Valid` field holds. Also `lam < 1` holds. But no equilibrium
starts at `K 0 = 0`. An equilibrium has positive capital at every date. So
component one of `main` fails without `hK0`. -/
theorem main_NEGATIVE_hK0 :
    ∃ e : ProductiveOwnershipEconomy (Fin 2),
      (∀ i, 0 ≤ e.μ i) ∧ (∀ i, 0 ≤ e.m i) ∧ (∀ i, 0 < e.φ i) ∧
      (∀ i, 0 < e.κ i) ∧ 0 < e.α ∧ e.α < 1 ∧ 0 < e.A ∧ e.m e.i0 = 0 ∧
      0 < e.μ e.i0 ∧ 0 < e.δ ∧ e.δ < 1 ∧ 0 < e.s ∧ e.s < 1 ∧
      0 ≤ e.lam ∧ e.lam ≤ 1 ∧ e.lam < 1 ∧ 0 < 1 + e.g ∧ 0 < e.δ + e.g ∧
      VotedOwnership.Simplex e.x0 ∧ e.K0 = 0 ∧
      ¬ ∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → Fin 2 → ℝ,
        e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0 := by
  refine ⟨{ witnessEcon with K0 := 0 }, witnessEcon_valid.hμ, witnessEcon_valid.hm,
    witnessEcon_valid.hφ, witnessEcon_valid.hκ, witnessEcon_valid.hα,
    witnessEcon_valid.hα1, witnessEcon_valid.hA, witnessEcon_valid.hm0,
    witnessEcon_valid.hμ0, witnessEcon_valid.hδ, witnessEcon_valid.hδ1,
    witnessEcon_valid.hs, witnessEcon_valid.hs1, witnessEcon_valid.hl0,
    witnessEcon_valid.hl1, by norm_num [witnessEcon], witnessEcon_valid.hg,
    witnessEcon_valid.hdg, witnessEcon_valid.hx0, rfl, ?_⟩
  rintro ⟨K, _L, _w, _r, _γ, _ℓ, _x, hE, hK0, -⟩
  have hpos := hE.K_pos 0
  rw [hK0] at hpos
  exact lt_irrefl 0 hpos

end MainExistence

#print axioms MainExistence.exists_unique
#print axioms MainExistence.stationary
#print axioms MainExistence.converges
#print axioms MainExistence.derived
#print axioms MainExistence.issue_pos
#print axioms MainExistence.floor
#print axioms MainExistence.balanced
#print axioms MainExistence.patient_limit
#print axioms MainExistence.main
#print axioms MainExistence.witnessEcon_valid
#print axioms MainExistence.main_witness
#print axioms MainExistence.main_NEGATIVE_hK0
