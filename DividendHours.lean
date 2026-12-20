/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdSaving

/-!
Status: PROVED. Stationary state, positive masses, partial depreciation and grant share below one. Hours equal the stated rule at dividend income. Household optimality beyond that is not concluded.
# Dividend income inside the hours decision (Stage 1107)

In Stages 1006-1028 the non-labour income `m_i` in the hours decision is a given number. Here it
is the household's own dividend income. A member of type `i` holds `x_i K / μ_i` of capital.
Keeping holdings constant, it can spend the net return `(r - δ) x_i K / μ_i` (Stage 1106), and
that is its `m_i`. Labour then depends on dividends and dividends on labour, through `K = k L`.

**Results.**
* `supply`, `supply_continuous`, `supply_antitone`: labour supplied when each type earns
  dividends `θ_i L` is continuous and falls as `L` rises.
* `labour_fixed`: with positive masses, there is exactly one positive `L` at which labour
  supplied on those dividends equals `L`.
* `dividend_equilibrium`: at the patient saving share `s*` (Stage 1106), the economy has a
  stationary equilibrium in the sense of Stage 1015 in which every type's non-labour income is
  its own dividend income, every household's hours are optimal given that income, and every
  household's constant plan is optimal (`β (1 - δ + r) = 1`). Its labour is the unique fixed
  point above.
* `no_labour_without_mass_NEGATIVE` (NEGATIVE): without positive masses, `labour_fixed` can
  fail. Zero mass supplies zero labour at every positive `L`.

**What this closes.** The incomes `m_i` of Stages 1014, 1015, 1025 and 1028 are no longer
given at the stationary state: they are dividends, and the hours decision uses them.

**Built on.** Stage 1003 (`lopt`, `lopt_mem`, `lopt_antitone_income`), Stage 1005
(`homogeneous`), Stage 1008 (`ks_identity`), Stage 1009 (`ks_sstar`), Stage 937
(`golden_rule_d`), Stage 985 (`exists_unique_fixed`, assembling Stages 968-969), Stage 1011 (`lopt_intra`),
Stage 1015 (`IsStationary`, `gamma_star`), Stage 1106.

**Not claimed here.** Dividends in the hours decision along the transition. The wage-only type
of Stage 1006 (`m_{i0} = 0`) is dropped: with `λ < 1` every type holds a positive share, so
every type has dividend income. All masses are assumed positive.
-/

namespace DividendHours

open scoped BigOperators
open Finset FactorPrices IntegratedStationary LabourAllTypes LabourTransition VotedOwnership

variable {I : Type*} [Fintype I]

theorem lopt_continuous_income {w φ : ℝ} : Continuous (fun m => lopt w m φ) := by
  unfold lopt LabourChoice.lstar
  exact continuous_const.max ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _)

/-- Labour supplied when type `i` earns non-labour income `θ i * L`. -/
noncomputable def supply (w : ℝ) (μ φ θ : I → ℝ) (L : ℝ) : ℝ :=
  ∑ i, μ i * lopt w (θ i * L) (φ i)

theorem supply_continuous (w : ℝ) (μ φ θ : I → ℝ) : Continuous (supply w μ φ θ) := by
  unfold supply
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (lopt_continuous_income.comp (continuous_const.mul continuous_id))

theorem supply_antitone {w : ℝ} (hw : 0 < w) {μ φ θ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hφ : ∀ i, 0 < φ i) (hθ : ∀ i, 0 ≤ θ i) {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    supply w μ φ θ L₂ ≤ supply w μ φ θ L₁ :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (lopt_antitone_income hw (hφ i) _ _ (mul_le_mul_of_nonneg_left h (hθ i))) (hμ i)

theorem labour_fixed [Nonempty I] {w : ℝ} (hw : 0 < w) {μ φ θ : I → ℝ} (hμ : ∀ i, 0 < μ i)
    (hφ : ∀ i, 0 < φ i) (hθ : ∀ i, 0 ≤ θ i) :
    ∃! L : ℝ, 0 < L ∧ supply w μ φ θ L = L := by
  set M := ∑ i, μ i
  have hM : 0 < M := sum_pos (fun i _ => hμ i) univ_nonempty
  have hle : ∀ L, 0 ≤ L → supply w μ φ θ L ≤ M := fun L hL =>
    sum_le_sum fun i _ => by
      have := (lopt_mem hw (mul_nonneg (hθ i) hL) (hφ i)).2
      nlinarith [hμ i]
  have h0 : 0 < supply w μ φ θ 0 := by
    unfold supply
    obtain ⟨j⟩ := ‹Nonempty I›
    apply sum_pos _ univ_nonempty
    intro i _
    apply mul_pos (hμ i)
    simp only [mul_zero]
    have hint : φ i * 0 ≤ w := by linarith
    rw [lopt_interior hw le_rfl (hφ i) hint, LabourChoice.lstar]
    apply div_pos (by linarith) (mul_pos (by linarith [hφ i]) hw)
  have hc : ContinuousOn (fun L => supply w μ φ θ L - L) (Set.Icc 0 M) :=
    ((supply_continuous w μ φ θ).sub continuous_id).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (supply w μ φ θ M - M) (supply w μ φ θ 0 - 0) :=
    ⟨by linarith [hle M hM.le], by linarith⟩
  obtain ⟨L, ⟨hL0, -⟩, hL⟩ := intermediate_value_Icc' hM.le hc hmem
  have hLe : supply w μ φ θ L = L := sub_eq_zero.mp hL
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hLe; linarith
  refine ⟨L, ⟨hLpos, hLe⟩, fun L' ⟨hL', hfix⟩ => ?_⟩
  rcases lt_trichotomy L' L with h | h | h
  · have := supply_antitone hw (fun i => (hμ i).le) hφ hθ h.le
    linarith
  · exact h
  · have := supply_antitone hw (fun i => (hμ i).le) hφ hθ h.le
    linarith

theorem output_scale {A α L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    output A α (L * k) L = L * (A * k ^ α) := by
  unfold output
  rw [Real.mul_rpow hL.le hk.le]
  have : L ^ α * L ^ (1 - α) = L := by
    rw [← Real.rpow_add hL]; simp
  calc A * (L ^ α * k ^ α) * L ^ (1 - α) = (L ^ α * L ^ (1 - α)) * (A * k ^ α) := by ring
    _ = L * (A * k ^ α) := by rw [this]

theorem dividend_equilibrium [Nonempty I] {μ φ κ : I → ℝ} {A α δ lam β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hκ : ∀ i, 0 < κ i) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : I → ℝ,
      IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x ∧
      (∀ i, m i = (r - δ) * (x i * K) / μ i) ∧ (∀ i, ℓ i = lopt w (m i) (φ i)) ∧
      β * (1 - δ + r) = 1 := by
  set s := LabourConverge.sstar α β δ
  have hs : 0 < s := LabourConverge.sstar_pos hα hβ hβ1 hδ
  set k := DepreciationGolden.kstar_d α A β δ
  have hks : ks A α s δ = k := LabourConverge.ks_sstar hβ hβ1 hδ
  have hk : 0 < k := hks ▸ ks_pos hA hs hδ
  set w := WageGrant.wage α A k
  set r := ModifiedGoldenRule.mpk α A k
  have hw : 0 < w := by
    show 0 < (1 - α) * A * k ^ α
    exact mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos hk α)
  have hR : β * (1 - δ + r) = 1 :=
    DepreciationGolden.golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ.le
  have hrd : 0 ≤ r - δ := by
    have : 1 - δ + r = 1 / β := by field_simp; linarith
    have h1 : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
    linarith
  have hγs := gamma_star_pos δ hδ hδ1
  obtain ⟨x, ⟨hxs, hxf⟩, -⟩ :=
    ManySaverInvariant.exists_unique_fixed (δ / (1 - δ)) lam κ hγs hl0 hl1 hκ
  set θ : I → ℝ := fun i => (r - δ) * x i * k / μ i
  have hθ : ∀ i, 0 ≤ θ i := fun i =>
    div_nonneg (mul_nonneg (mul_nonneg hrd (hxs.1 i)) hk.le) (hμ i).le
  obtain ⟨L, ⟨hL, hfix⟩, -⟩ := labour_fixed hw hμ hφ hθ
  set K := L * k
  have hK : 0 < K := mul_pos hL hk
  set m : I → ℝ := fun i => θ i * L
  have hm : ∀ i, 0 ≤ m i := fun i => mul_nonneg (hθ i) hL.le
  have hKL : K / L = k := by simp only [K]; field_simp
  have hpw := EnterpriseInvest.prices_per_worker A α K L hK hL
  refine ⟨K, L, w, r, EnterpriseInvest.issueRate δ K (EnterpriseInvest.invest δ K K), fun i => lopt w (m i) (φ i), x, m,
    { K_pos := hK
      L_pos := hL
      hours_nonneg := fun i => (lopt_mem hw (hm i) (hφ i)).1
      hours := fun i => HouseholdPlan.lopt_intra hw (hm i) (hφ i)
      clear := hfix.symm
      wage_eq := by rw [hpw.2, hKL]
      rent_eq := by rw [hpw.1, hKL]
      accum := by
        rw [output_scale hL hk]
        have hid := ks_identity hα1 hA hs hδ
        rw [hks] at hid
        simp only [K]
        linear_combination (-L) * hid
      issue := (EnterpriseInvest.eq_issueRate_iff _ _ _ _ hδ1 hK).1 rfl
      shares := by rw [gamma_star δ K hδ1 hK]; exact hxf
      simplex := hxs }, fun i => ?_, fun _ => rfl, hR⟩
  show (r - δ) * x i * k / μ i * L = (r - δ) * (x i * (L * k)) / μ i
  ring

/-- NEGATIVE. Drop positive masses in `labour_fixed`.
There is one type. Its mass is zero. Its leisure weight is one.
Its dividend coefficient is zero. Supply is zero for every `L`.
So no positive `L` is a fixed point. -/
theorem no_labour_without_mass_NEGATIVE :
    ¬ (∀ i : Unit, 0 < (fun _ => (0 : ℝ)) i) ∧
      ¬ ∃! L : ℝ, 0 < L ∧
        supply (I := Unit) 1 (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) L = L := by
  refine ⟨by simp, ?_⟩
  rintro ⟨L, ⟨hL, hfix⟩, -⟩
  have hsupply : supply (I := Unit) 1 (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ => (0 : ℝ)) L = 0 := by
    simp [supply]
  rw [hsupply] at hfix
  linarith

end DividendHours

#print axioms DividendHours.no_labour_without_mass_NEGATIVE
#print axioms DividendHours.lopt_continuous_income
#print axioms DividendHours.supply_continuous
#print axioms DividendHours.supply_antitone
#print axioms DividendHours.labour_fixed
#print axioms DividendHours.output_scale
#print axioms DividendHours.dividend_equilibrium
