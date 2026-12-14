import ChosenContributions
import EvidenceMechanism

/-! Stage 822 : the welfare objective, and the test that maximises it.

Before this stage no welfare objective was specified. Here it is stated: the utilitarian sum of members' lifetime
utilities `Σ_h U_h` (819), where the fund's gross return is `R(σ) = 1 + n(σ) / S*`, `S*` the chosen total contribution
(819) and `n(σ)` the expected net productive inflow per date under test `σ` (the 804 floor numerator: expected
certified dividend minus expected payments on false accepts, 821).

(i)   `utility_mono`: each member's utility at its chosen contribution rises with the fund return.
(ii)  `every_member_prefers`: among the tests that stop false claims, the 821 test `σ*` gives every member at least the
      utility of any other such test. So it is a Pareto-best test, not only a utilitarian one.
(iii) `welfare_max`: hence `σ*` maximises the utilitarian sum, and any other objective that increases in each
      member's utility.
(iv)  `welfare_equilibrium`: at `σ*` with a non-negative expected net inflow, every member also does at least as well
      as with any storage plan (819 (iv)).

The objective is stated, not derived: a different social objective (for example one that weighs the seller or
outsiders) may choose differently. Not claimed: optimality over rules outside the stated family (test family of 821,
fair shares of 802, steady state of 801). -/
noncomputable section
open scoped BigOperators
open Finset

namespace WelfareObjective
open ChosenContributions EvidenceMechanism

/-- The fund return at net inflow `n` and total contribution `S`. -/
def R (S n : ℝ) : ℝ := 1 + n / S

/-- (i) Utility at the chosen contribution rises with the return. -/
theorem utility_mono {δ w R₁ R₂ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) :
    U δ w R₁ (tstar δ w) ≤ U δ w R₂ (tstar δ w) := by
  obtain ⟨hs, _⟩ := tstar_mem hδ hw
  unfold U
  have := Real.log_le_log (mul_pos h1 hs) (mul_le_mul_of_nonneg_right h12 hs.le)
  nlinarith

theorem R_mono {S n₁ n₂ : ℝ} (hS : 0 < S) (h : n₁ ≤ n₂) : R S n₁ ≤ R S n₂ := by
  unfold R
  have := div_le_div_of_nonneg_right h hS.le
  linarith

/-- (ii) Every member weakly prefers the test `σ*` to every other test that stops false claims. -/
theorem every_member_prefers {π d w a b lo Sv σ δh wh : ℝ} (hS : 0 < Sv) (hδ : 0 < δh) (hw : 0 < wh)
    (hlo : lo ≤ σ) (h1 : σ ≤ 1) (hR : 0 < R Sv (fl π d w a b σ)) :
    U δh wh (R Sv (fl π d w a b σ)) (tstar δh wh)
      ≤ U δh wh (R Sv (fl π d w a b (sstar π d w a b lo))) (tstar δh wh) :=
  utility_mono hδ hw hR (R_mono hS (best_test hlo h1).2.2)

variable {H : Type*} [Fintype H]

/-- The utilitarian objective. -/
def W (δ wv : H → ℝ) (Rv : ℝ) : ℝ := ∑ h, U (δ h) (wv h) Rv (tstar (δ h) (wv h))

/-- (iii) The test `σ*` maximises utilitarian welfare among tests that stop false claims. -/
theorem welfare_max {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h) {π d w a b lo Sv σ : ℝ}
    (hS : 0 < Sv) (hlo : lo ≤ σ) (h1 : σ ≤ 1) (hR : 0 < R Sv (fl π d w a b σ)) :
    W δ wv (R Sv (fl π d w a b σ)) ≤ W δ wv (R Sv (fl π d w a b (sstar π d w a b lo))) :=
  sum_le_sum (fun h _ => every_member_prefers hS (hδ h) (hw h) hlo h1 hR)

/-- (iv) The welfare-best test with the members' chosen contributions, and participation. -/
theorem welfare_equilibrium [Nonempty H] {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h)
    {π d w a b B k : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k)
    (hR : ∀ σ, s0 a B k ≤ σ → σ ≤ 1 → 0 < R (S δ wv) (fl π d w a b σ))
    (hn : 0 ≤ fl π d w a b (sstar π d w a b (s0 a B k))) :
    let σs := sstar π d w a b (s0 a B k)
    ClaimsIncentive.gain (1 - al a σs) B k ≤ 0 ∧
    (∀ σ, s0 a B k ≤ σ → σ ≤ 1 →
      W δ wv (R (S δ wv) (fl π d w a b σ)) ≤ W δ wv (R (S δ wv) (fl π d w a b σs))) ∧
    (∀ h, ∀ τ, 0 < τ → τ < wv h → U (δ h) (wv h) 1 τ ≤ U (δ h) (wv h) (R (S δ wv) (fl π d w a b σs)) (tstar (δ h) (wv h))) := by
  intro σs
  have hS := S_pos hδ hw
  have he := evidence_equilibrium (π := π) (d := d) (w := w) (b := b) (m := 0) ha hB hk
  refine ⟨he.2.2.1, fun σ h0 h1 => welfare_max hδ hw hS h0 h1 (hR σ h0 h1), fun h τ h0 h1 => ?_⟩
  exact (join_beats_storage (hδ h) (hw h) hS hn h0 h1).1

#print axioms WelfareObjective.utility_mono
#print axioms WelfareObjective.R_mono
#print axioms WelfareObjective.every_member_prefers
#print axioms WelfareObjective.welfare_max
#print axioms WelfareObjective.welfare_equilibrium

end WelfareObjective
