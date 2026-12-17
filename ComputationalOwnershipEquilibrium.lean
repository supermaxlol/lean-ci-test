/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL. Linked core legs 1 to 3 share households and derived spending. Operator split is supplied. Project and buyer-book legs are unlinked cited parts. Taste range and unit-cost positivity are not in the bundle hypotheses.

-/
import ComputeIndustryGE
import ComputeGovernance
import ComputeEventStateContracts
import ComputeProjectFinanceability

/-!
# One-period computational ownership equilibrium (Stage 1146)

Stage 1137 cleared the compute industry with buyers' spending `M` given. Here `M` comes from the
households of Stage 1130. Each household spends a share `θ ∈ [0, 1]` of its consumption on compute
(log utility over goods and compute, so the share is constant).

**The bundle** `one_period_bundle_supplied_parts` (not a linked capstone: legs 4 and 5 use unrelated variables), at every date `t`, for every household distribution:

1. every household's saving is chosen and the capital and goods markets clear, and incomes add up
   to output (Stage 1130);
2. compute spending is derived: `M_t = θ Σ con_i = θ (1 - αβ) Y_t`;
3. with `θ > 0` and unit cost `c > 0`, the compute industry clears at the price `c`: operators'
   outputs add up to `M_t / c`, input use to `a_k M_t / c`, and every operator earns zero profit
   (Stages 1136, 1137);
4. each project at the competitive rent needs no cash buffer and is financeable exactly when
   construction and the suppliers' outside option fit in its subscriptions (Stage 1140);
5. the buyer's book owes `price` times the recognised finished jobs (Stage 1142).

* `spending_derived`: item 2 alone.
* `no_compute_demand` (NEGATIVE): with `θ = 0` nobody buys compute, and producing nothing is
  optimal at any price at or below cost (Stage 1136 `no_production`).
* `owners_not_pinned` (NEGATIVE): neither the households' ownership split (Stage 1131) nor the
  operators' market shares (Stage 1137) is determined by the equilibrium.

**Built on.** Stage 1130 (`equilibrium`, `goods_clear`, `law`), Stage 1131 (`distribution_free`),
Stage 1136 (`no_production`), Stage 1137 (`outputs_clear`, `inputs_clear`, `zero_profits`,
`split_free`), Stage 1140 (`nonnegative_replicate_no_buffer`), Stage 1142 (`buyer_owes`).

**Status: PARTIAL.** One period of the dynamic economy at a time; log utility, full depreciation;
compute is a consumption good, not an input to goods production; the resource cost of compute
inputs is not taken out of goods output.

**Not claimed.** Any number about a real economy.
-/

namespace ComputationalOwnershipEquilibrium

open scoped BigOperators
open Finset JointHouseholdSaving

variable {ι : Type*} [Fintype ι] {A α β K0 : ℝ}

/-- Compute spending at date `t`: the share `θ` of all consumption. -/
noncomputable def M (A α β K0 θ : ℝ) (h : Households ι K0) (t : ℕ) : ℝ :=
  θ * ∑ i, con A α β K0 h i t

/-- **Compute spending is derived from households.** -/
theorem spending_derived (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (θ : ℝ) (h : Households ι K0) (t : ℕ) :
    M A α β K0 θ h t = θ * (1 - α * β) * Yp A α β K0 t := by
  have := goods_clear hA hα hβ hK0 h t
  rw [law] at this
  unfold M
  linear_combination θ * this

theorem spending_pos (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (hK0 : 0 < K0)
    {θ : ℝ} (hθ : 0 < θ) (h : Households ι K0) (t : ℕ) : 0 < M A α β K0 θ h t := by
  rw [spending_derived hA hα hβ hK0]
  exact mul_pos (mul_pos hθ (by linarith)) (Yp_pos hA hα hβ hK0 t)

/-- **Bundle of supplied parts.** Legs 1 to 3 share the household economy. Legs 4 and 5 are cited parts with unrelated project and buyer-book variables. They are not linked to the economy. The linked core is `one_period_linked_core`. -/
theorem one_period_bundle_supplied_parts {κ J : Type*} [Fintype κ] [Fintype J]
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (θ : ℝ) (a q : κ → ℝ) (σ : J → ℝ)
    (hσ : ∑ j, σ j = 1) (t : ℕ)
    {qh δh ρ B : ℝ} (hqh : 0 ≤ qh) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (S Kc R : ℝ) (n : ℕ)
    {P : Type*} (buyer op : P) (price : ℕ) (hist : List (EscPrimitives.Event
      ComputeEventStateContracts.JobKind)) (Rec : Finset ℕ) :
    -- 1. households and markets
    (∑ i, kap A α β K0 h i t = Kp A α β K0 t ∧
      ∑ i, con A α β K0 h i t + Kp A α β K0 (t + 1) = Yp A α β K0 t ∧
      ∑ i, inc A α β K0 h i t = Yp A α β K0 t) ∧
    -- 2. compute spending derived
    M A α β K0 θ h t = θ * (1 - α * β) * Yp A α β K0 t ∧
    -- 3. the compute industry clears at unit cost with zero profits
    (∑ j, ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j =
        M A α β K0 θ h t / JointComputeFactorChoice.unitCost q a ∧
      (∀ k, ∑ j, a k * ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j =
        a k * (M A α β K0 θ h t / JointComputeFactorChoice.unitCost q a)) ∧
      ∀ j, JointComputeFactorChoice.profit (JointComputeFactorChoice.unitCost q a) q
        (ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j)
        (fun k => a k * ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j) = 0) ∧
    -- 4. projects financeable without a buffer at the competitive rent
    (FormationLedgerCore.CashSafe (S - (Kc + R)) (List.replicate n (qh * ρ * B)) ↔ Kc + R ≤ S) ∧
    -- 5. the buyer's book
    RightsObligations.total (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract buyer op price) hist Rec) =
      price * hist.countP fun e => decide (e.id ∈ Rec ∧ e.kind = .done) := by
  refine ⟨⟨capital_clears hA hα hβ hK0 h t, goods_clear hA hα hβ hK0 h t,
      incomes_exhaust hA hα hβ hK0 h t⟩, spending_derived hA hα hβ hK0 θ h t,
    ⟨ComputeIndustryGE.outputs_clear hσ, ComputeIndustryGE.inputs_clear hσ,
      fun j => ComputeIndustryGE.zero_profits j⟩,
    (ComputeProjectFinanceability.nonnegative_replicate_no_buffer (δh := δh) hqh hρ hB S Kc R n).2,
    ComputeEventStateContracts.buyer_owes buyer op price hist Rec⟩

/-- **Linked core.** Only legs 1 to 3 of the bundle. These share the
households, derived spending and operator split. Project finance and
buyer-book legs are excluded. They remain cited parts, not equilibrium
links. The split `σ` is supplied. No taste range or unit-cost positivity
is claimed. -/
theorem one_period_linked_core {κ J : Type*} [Fintype κ] [Fintype J]
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (θ : ℝ) (a q : κ → ℝ) (σ : J → ℝ)
    (hσ : ∑ j, σ j = 1) (t : ℕ) :
    (∑ i, kap A α β K0 h i t = Kp A α β K0 t ∧
      ∑ i, con A α β K0 h i t + Kp A α β K0 (t + 1) = Yp A α β K0 t ∧
      ∑ i, inc A α β K0 h i t = Yp A α β K0 t) ∧
    M A α β K0 θ h t = θ * (1 - α * β) * Yp A α β K0 t ∧
    (∑ j, ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j =
        M A α β K0 θ h t / JointComputeFactorChoice.unitCost q a ∧
      (∀ k, ∑ j, a k * ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j =
        a k * (M A α β K0 θ h t / JointComputeFactorChoice.unitCost q a)) ∧
      ∀ j, JointComputeFactorChoice.profit (JointComputeFactorChoice.unitCost q a) q
        (ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j)
        (fun k => a k * ComputeIndustryGE.out q a (M A α β K0 θ h t) σ j) = 0) := by
  have hb := one_period_bundle_supplied_parts (κ := κ) (J := J) (P := Unit)
    hA hα hβ hK0 h θ a q σ hσ t (qh := 0) (δh := 0) (ρ := 0) (B := 0)
    le_rfl le_rfl le_rfl 0 0 0 0 () () 0 [] ∅
  exact ⟨hb.1, hb.2.1, hb.2.2.1⟩

/-- **Witness.** One household, one input and one operator. The linked
core is applied at concrete parameters. Derived spending is positive. -/
theorem one_period_linked_core_witness :
    ∃ h : Households Unit 1,
      0 < M 2 (1 / 2) (1 / 2) 1 (1 / 2) h 0 ∧
      M 2 (1 / 2) (1 / 2) 1 (1 / 2) h 0 =
        (1 / 2) * (1 - (1 / 2) * (1 / 2)) * Yp 2 (1 / 2) (1 / 2) 1 0 := by
  let h : Households Unit 1 :=
    ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one,
      fun _ => Or.inl one_pos, by simp, by simp⟩
  have hcore := one_period_linked_core (ι := Unit) (κ := Unit) (J := Unit)
    (A := 2) (α := 1 / 2) (β := 1 / 2) (K0 := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos h (1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp) 0
  exact ⟨h, spending_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num : (0:ℝ) < 1 / 2) h 0, hcore.2.1⟩

/-- **NEGATIVE: with no taste for compute, nothing is produced.** -/
theorem no_compute_demand (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (t : ℕ) : M A α β K0 0 h t = 0 := by
  rw [spending_derived hA hα hβ hK0]; ring

/-- **NEGATIVE: the equilibrium does not pin who owns the operators.** Any two divisions of the
derived demand give the same totals. -/
theorem owners_not_pinned {κ J : Type*} [Fintype κ] [Fintype J] {a q : κ → ℝ} {σ σ' : J → ℝ}
    (hσ : ∑ j, σ j = 1) (hσ' : ∑ j, σ' j = 1) (Mt : ℝ) (k : κ) :
    ∑ j, ComputeIndustryGE.out q a Mt σ j = ∑ j, ComputeIndustryGE.out q a Mt σ' j ∧
      ∑ j, a k * ComputeIndustryGE.out q a Mt σ j = ∑ j, a k * ComputeIndustryGE.out q a Mt σ' j :=
  ComputeIndustryGE.split_free hσ hσ' k

end ComputationalOwnershipEquilibrium

#print axioms ComputationalOwnershipEquilibrium.spending_derived
#print axioms ComputationalOwnershipEquilibrium.spending_pos
#print axioms ComputationalOwnershipEquilibrium.one_period_bundle_supplied_parts
#print axioms ComputationalOwnershipEquilibrium.one_period_linked_core
#print axioms ComputationalOwnershipEquilibrium.one_period_linked_core_witness
#print axioms ComputationalOwnershipEquilibrium.no_compute_demand
#print axioms ComputationalOwnershipEquilibrium.owners_not_pinned
