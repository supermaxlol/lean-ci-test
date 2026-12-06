import Mathlib

/-!
# Stage 864: Strategy-proof VCG project allocation and Gale–Shapley investor–enterprise matching

Ported and adapted to Lean 4.35 from `PaperLib.Optimization.GameTheory.VickreyClarkeGroves`,
`QuasilinearVCG`, and `StableMatching` (The PaperLib contributors, Apache 2.0 license), with
original interest-free funding mechanism bridges appended below. All proofs depend strictly on
`[propext, Classical.choice, Quot.sound]`.

## Contents
1. **VCG & reverse-procurement mechanisms (`VCGCore`)**: social-welfare maximisation, reverse
   procurement payment non-negativity, and positive information-rent witnesses.
2. **Quasilinear Clarke-pivot VCG (`QuasilinearCore`)**: dominant-strategy incentive compatibility
   (`isDSIC_clarkePayment`), ex-post individual rationality (`isExPostIROn_clarkePayment`), and
   the zero-payment non-DSIC sharpness boundary (`not_isDSIC_zero_of_maximizesWelfare`).
3. **Gale–Shapley stable matching (`MatchingCore`)**: guaranteed existence of stable matchings
   (`nonempty_stableMatchings`), Rural Hospitals matched-set invariance (`isSome_eq_of_isStableMatching`),
   and strict proposer-vs-receiver optimality separation.
4. **Interest-free allocation & matching bridge (`OwnershipMechanismBridge`)**:
   - `clarke_project_allocation_dsic_and_ir`: combines welfare optimality, DSIC, and ex-post IR
     for Clarke-pivot project/reserve allocation without debt.
   - `investor_enterprise_stable_matching_invariance`: proves existence of a stable matching
     between finite investors and enterprises and invariance of the matched set across all stable
     matchings.
-/

namespace StrategyProofAllocationVCG

namespace VCGCore
/-!
# Vickrey–Clarke–Groves Mechanisms and Clarke Pivot Auctions

Foundational mechanism-design infrastructure for quasi-linear Vickrey–Clarke–Groves (VCG)
mechanisms with Clarke pivot transfers and reverse procurement auction specializations. All results
are proved under standard Lean axioms:

1. **General VCG mechanisms (`Optimization.VCGMechanism`)**: finite agent set `I`, finite
   feasible outcome set `feasible : Finset α`, principal valuation `principalVal : α → ℝ`, private
   agent type spaces `TypeSpace : I → Type*`, valuations `agentVal`, and nonempty agent-independent
   outside-option sets `outsideFeasible i ⊆ feasible` on which agent `i` has zero valuation.
2. **Social welfare and efficient allocations**: real-valued `Optimization.socialWelfare`,
   `WithBot ℝ`-valued `Optimization.extendedSocialWelfare`, efficiency predicate
   `Optimization.IsWelfareMaximizing`, and canonical welfare-maximizing allocation rule
   `Optimization.canonicalAlloc`.
3. **Clarke pivot transfers and fundamental VCG theorems**: counterfactual welfare
   `Optimization.counterfactualWelfare`, Clarke pivot transfer `Optimization.clarkeTransfer`,
   quasi-linear agent utility `Optimization.agentUtility`, dominant-strategy incentive compatibility
   (`Optimization.IsWelfareMaximizing.dsic`), allocative efficiency
   (`Optimization.IsWelfareMaximizing.allocativeEfficiency` and
   `Optimization.IsWelfareMaximizing.extendedSocialWelfare_le`), and individual rationality
   (`Optimization.IsWelfareMaximizing.individualRationality`).
4. **Reverse procurement auction specialization (`Optimization.ReverseProcurementVCG`)**: item
   partition `Optimization.sellerItems` across sellers `I`, normalized bundle costs, embedding
   `Optimization.ReverseProcurementVCG.toVCGMechanism`, procurement payment rule
   `Optimization.ReverseProcurementVCG.procurementPayment`, exact identification with the Clarke
   pivot transfer (`Optimization.ReverseProcurementVCG.procurementPayment_eq_clarkeTransfer`), DSIC,
   efficiency, individual rationality, non-negative information rent, and a concrete two-seller
   witness (`Optimization.twoSellerProcurementWitness`).

## Main definitions

- `Optimization.VCGMechanism`, `Optimization.TypeProfile`, `Optimization.socialWelfare`,
  `Optimization.extendedSocialWelfare`, `Optimization.IsWelfareMaximizing`,
  `Optimization.canonicalAlloc`.
- `Optimization.counterfactualWelfare`, `Optimization.clarkeTransfer`,
  `Optimization.agentUtility`.
- `Optimization.sellerItems`, `Optimization.ReverseProcurementVCG`,
  `Optimization.ReverseProcurementVCG.sellerItems`,
  `Optimization.ReverseProcurementVCG.toVCGMechanism`,
  `Optimization.ReverseProcurementVCG.procurementPayment`.
- `Optimization.twoSellerProcurementWitness`, `Optimization.twoSellerCostProfile`.

## Main results

- `Optimization.feasible_nonempty`, `Optimization.isWelfareMaximizing_canonicalAlloc`,
  `Optimization.counterfactualWelfare_spec`, `Optimization.counterfactualWelfare_update`,
  `Optimization.clarkeTransfer_eq_welfare_sub`, `Optimization.agentUtility_eq_mixedWelfare_sub`.
- `Optimization.IsWelfareMaximizing.dsic`,
  `Optimization.IsWelfareMaximizing.allocativeEfficiency`,
  `Optimization.IsWelfareMaximizing.extendedSocialWelfare_le`,
  `Optimization.IsWelfareMaximizing.individualRationality`,
  `Optimization.IsWelfareMaximizing.individualRationality_self`,
  `Optimization.canonicalAlloc_dsic`, `Optimization.canonicalAlloc_allocativeEfficiency`,
  `Optimization.canonicalAlloc_extendedSocialWelfare_le`,
  `Optimization.canonicalAlloc_individualRationality`,
  `Optimization.canonicalAlloc_individualRationality_self`.
- `Optimization.ReverseProcurementVCG.procurementPayment_eq_clarkeTransfer`,
  `Optimization.ReverseProcurementVCG.procurement_dsic`,
  `Optimization.ReverseProcurementVCG.procurement_allocativeEfficiency`,
  `Optimization.ReverseProcurementVCG.procurement_individualRationality`,
  `Optimization.ReverseProcurementVCG.procurement_individualRationality_self`,
  `Optimization.ReverseProcurementVCG.procurement_informationRent_nonneg`,
  `Optimization.ReverseProcurementVCG.procurement_reportedCost_le_payment`,
  `Optimization.ReverseProcurementVCG.procurementPayment_nonneg`.
- `Optimization.twoSellerProcurementWitness_alloc_eq`,
  `Optimization.twoSellerProcurementWitness_positive_informationRent`,
  `Optimization.twoSellerProcurementWitness_payment_eq`,
  `Optimization.twoSellerProcurementWitness_cost_lt_payment`.

## References

- W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, J. Finance 16(1),
  8–37, 1961.
- E. H. Clarke, *Multipart pricing of public goods*, Public Choice 11, 17–33, 1971.
- T. Groves, *Incentives in teams*, Econometrica 41(4), 617–631, 1973,
  `doi:10.2307/1914085`.
- J. Green and J.-J. Laffont, *Characterization of satisfactory mechanisms for the revelation of
  preferences for public goods*, Econometrica 45(2), 427–438, 1977, `doi:10.2307/1911219`.
- N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Chapter 9, Cambridge University Press, 2007.
-/




/-! ### 1. General VCG mechanisms and social welfare -/

/-- A quasi-linear Vickrey–Clarke–Groves (VCG) mechanism with finite agent index set `I`, outcome
space `α`, finite feasible outcome set `feasible`, principal valuation `principalVal`, private
agent type spaces `TypeSpace`, agent valuations `agentVal`, and nonempty outside-option sets
`outsideFeasible i ⊆ feasible` on which agent `i` receives zero value. -/
@[ext]
structure VCGMechanism (I α : Type*) [Fintype I] [DecidableEq I] where
  /-- Finite set of feasible outcomes. -/
  feasible : Finset α
  /-- Principal's (social planner's or auctioneer's) baseline valuation for each outcome. -/
  principalVal : α → ℝ
  /-- Private type space for each agent `i : I`. -/
  TypeSpace : I → Type*
  /-- Agent `i`'s valuation for outcome `a` when holding private type `θi`. -/
  agentVal : ∀ i, TypeSpace i → α → ℝ
  /-- Nonempty subset of feasible outcomes in which agent `i` does not participate. -/
  outsideFeasible : I → Finset α
  /-- Every outside-option outcome for agent `i` is feasible. -/
  outsideFeasible_subset : ∀ i, outsideFeasible i ⊆ feasible
  /-- Each agent `i` has at least one feasible outside-option outcome. -/
  outsideFeasible_nonempty : ∀ i, (outsideFeasible i).Nonempty
  /-- Agent `i` derives zero valuation from any outcome in `outsideFeasible i`. -/
  agentVal_outside_zero : ∀ i θ a, a ∈ outsideFeasible i → agentVal i θ a = 0

namespace VCGMechanism

section GeneralVCG

variable {I α : Type*} [Fintype I] [DecidableEq I]

/-- A profile of private types assigning one element of `M.TypeSpace i` to each agent `i : I`. -/
abbrev TypeProfile (M : VCGMechanism I α) := ∀ i, M.TypeSpace i

/-- Definitional unfolding of `Optimization.TypeProfile`. -/
theorem typeProfile_def (M : VCGMechanism I α) :
    M.TypeProfile = (∀ i, M.TypeSpace i) :=
  rfl

/-- Total social welfare of outcome `a : α` under type profile `θ`, defined as the principal's
valuation plus the sum of all agents' valuations. -/

def socialWelfare (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) : ℝ :=
  M.principalVal a + ∑ i, M.agentVal i (θ i) a

/-- Definitional unfolding of `Optimization.socialWelfare`. -/
theorem socialWelfare_def (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.socialWelfare θ = fun a ↦ M.principalVal a + ∑ i, M.agentVal i (θ i) a :=
  rfl

/-- Evaluation of `Optimization.socialWelfare`. -/
@[simp, grind =]
theorem socialWelfare_apply (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) :
    M.socialWelfare θ a = M.principalVal a + ∑ i, M.agentVal i (θ i) a :=
  rfl

/-- Extended-real social welfare of outcome `a : α` under type profile `θ`, equal to
`↑(M.socialWelfare θ a)` on `M.feasible` and `⊥` outside `M.feasible`. -/

noncomputable def extendedSocialWelfare (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) :
    WithBot ℝ := by
  classical
  exact if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥

/-- Definitional unfolding of `Optimization.extendedSocialWelfare`. -/
theorem extendedSocialWelfare_def (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.extendedSocialWelfare θ =
      fun a ↦ by classical exact if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥ :=
  rfl

/-- On feasible outcomes, `Optimization.extendedSocialWelfare` coerces `M.socialWelfare`. -/
@[simp, grind =]
theorem extendedSocialWelfare_of_mem {M : VCGMechanism I α} {θ : M.TypeProfile} {a : α}
    (ha : a ∈ M.feasible) :
    M.extendedSocialWelfare θ a = ↑(M.socialWelfare θ a) := by
  rw [extendedSocialWelfare_def]
  dsimp only
  split_ifs
  rfl

/-- Outside `M.feasible`, `Optimization.extendedSocialWelfare` equals `⊥`. -/
@[simp, grind =]
theorem extendedSocialWelfare_of_notMem {M : VCGMechanism I α} {θ : M.TypeProfile} {a : α}
    (ha : a ∉ M.feasible) :
    M.extendedSocialWelfare θ a = ⊥ := by
  rw [extendedSocialWelfare_def]
  dsimp only
  split_ifs
  rfl

/-- Conditional evaluation of `Optimization.extendedSocialWelfare` when `α` has decidable
equality. -/
theorem extendedSocialWelfare_apply [DecidableEq α] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a =
      if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥ := by
  split_ifs with ha
  · exact extendedSocialWelfare_of_mem ha
  · exact extendedSocialWelfare_of_notMem ha

/-- Order comparison in `WithBot ℝ` against a feasible outcome reduces to conditional real
comparison on `M.feasible`. -/
theorem extendedSocialWelfare_le_of_mem {M : VCGMechanism I α} {θ : M.TypeProfile} {a b : α}
    (hb : b ∈ M.feasible) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ b ↔
      (a ∈ M.feasible → M.socialWelfare θ a ≤ M.socialWelfare θ b) := by
  rw [extendedSocialWelfare_of_mem hb]
  by_cases ha : a ∈ M.feasible
  · rw [extendedSocialWelfare_of_mem ha, WithBot.coe_le_coe]
    exact ⟨fun h _ ↦ h, fun h ↦ h ha⟩
  · rw [extendedSocialWelfare_of_notMem ha]
    simp [ha]

/-- Whenever at least one agent exists, `M.feasible` is nonempty because `M.outsideFeasible i`
is a nonempty subset of `M.feasible`. -/
theorem feasible_nonempty [Nonempty I] (M : VCGMechanism I α) : M.feasible.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a, ha⟩ := M.outsideFeasible_nonempty i
  exact ⟨a, M.outsideFeasible_subset i ha⟩

/-- An allocation rule `alloc : M.TypeProfile → α` is welfare-maximizing if for every reported
profile `θ`, `alloc θ ∈ M.feasible` and `alloc θ` maximizes `M.socialWelfare θ` over
`M.feasible`. -/

def IsWelfareMaximizing (M : VCGMechanism I α) (alloc : M.TypeProfile → α) : Prop :=
  ∀ θ, alloc θ ∈ M.feasible ∧ ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)

/-- Definitional unfolding of `Optimization.IsWelfareMaximizing`. -/
theorem isWelfareMaximizing_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc =
      (∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)) :=
  rfl

/-- Logical characterization of `Optimization.IsWelfareMaximizing`. -/
@[simp, grind =]
theorem isWelfareMaximizing_iff (M : VCGMechanism I α) (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc ↔
      ∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ) :=
  Iff.rfl

/-- Every outcome chosen by a welfare-maximizing allocation rule is feasible. -/
theorem IsWelfareMaximizing.feasible {M : VCGMechanism I α} {alloc : M.TypeProfile → α}
    (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile) : alloc θ ∈ M.feasible :=
  (h θ).1

/-- Extended-real characterization of `Optimization.IsWelfareMaximizing` via
`Optimization.extendedSocialWelfare`. -/
theorem isWelfareMaximizing_iff_extendedSocialWelfare (M : VCGMechanism I α)
    (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc ↔
      ∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a, M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (alloc θ) := by
  refine forall_congr' fun θ ↦ and_congr_right fun hmem ↦ ?_
  simp only [extendedSocialWelfare_le_of_mem hmem]

/-- Canonical welfare-maximizing allocation rule selected from the finite nonempty feasible set
`M.feasible` via `Finset.exists_max_image`. -/

noncomputable def canonicalAlloc [Nonempty I] (M : VCGMechanism I α) : M.TypeProfile → α :=
  fun θ ↦ (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose

/-- Definitional unfolding of `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_def [Nonempty I] (M : VCGMechanism I α) :
    M.canonicalAlloc =
      fun θ ↦ (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose :=
  rfl

/-- Outcomes selected by `Optimization.canonicalAlloc` belong to `M.feasible`. -/
@[simp]
theorem canonicalAlloc_mem_feasible [Nonempty I] (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.canonicalAlloc θ ∈ M.feasible :=
  (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose_spec.1

/-- `Optimization.canonicalAlloc` satisfies `Optimization.IsWelfareMaximizing`. -/
theorem isWelfareMaximizing_canonicalAlloc [Nonempty I] (M : VCGMechanism I α) :
    M.IsWelfareMaximizing M.canonicalAlloc := fun θ ↦
  (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose_spec

/-! ### 2. Counterfactual welfare, Clarke pivot transfers, and agent utilities -/

/-- Counterfactual maximum social welfare achievable without agent `i` under profile `θ`,
defined as the maximum of `M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a`
over `a ∈ M.outsideFeasible i`. -/

noncomputable def counterfactualWelfare (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) : ℝ :=
  let f : α → ℝ := fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a
  f ((M.outsideFeasible i).exists_max_image f (M.outsideFeasible_nonempty i)).choose

/-- Definitional unfolding of `Optimization.counterfactualWelfare`. -/
theorem counterfactualWelfare_def (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) :
    M.counterfactualWelfare i θ =
      let f : α → ℝ := fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a
      f ((M.outsideFeasible i).exists_max_image f (M.outsideFeasible_nonempty i)).choose :=
  rfl

/-- Characterization of `Optimization.counterfactualWelfare`: the maximum over
`M.outsideFeasible i` is attained at some `a ∈ M.outsideFeasible i` and dominates every outcome
in `M.outsideFeasible i`. -/
theorem counterfactualWelfare_spec (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) :
    (∃ a ∈ M.outsideFeasible i,
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a =
        M.counterfactualWelfare i θ) ∧
    (∀ a ∈ M.outsideFeasible i,
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a ≤
        M.counterfactualWelfare i θ) := by
  have h := ((M.outsideFeasible i).exists_max_image
    (fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a)
    (M.outsideFeasible_nonempty i)).choose_spec
  exact ⟨⟨_, h.1, rfl⟩, h.2⟩

/-- On any outcome `a ∈ M.outsideFeasible i`, agent `i`'s valuation vanishes, so total social
welfare reduces to the sum excluding agent `i`. -/
theorem socialWelfare_eq_of_mem_outsideFeasible {M : VCGMechanism I α} {i : I}
    (θ : M.TypeProfile) {a : α} (ha : a ∈ M.outsideFeasible i) :
    M.socialWelfare θ a =
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a := by
  rw [socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ M.agentVal j (θ j) a) (Finset.mem_univ i),
    M.agentVal_outside_zero i (θ i) a ha, zero_add]

/-- Every outcome in `M.outsideFeasible i` has social welfare at most
`M.counterfactualWelfare i θ`. -/
theorem socialWelfare_le_counterfactualWelfare_of_mem {M : VCGMechanism I α} {i : I}
    (θ : M.TypeProfile) {a : α} (ha : a ∈ M.outsideFeasible i) :
    M.socialWelfare θ a ≤ M.counterfactualWelfare i θ := by
  rw [M.socialWelfare_eq_of_mem_outsideFeasible θ ha]
  exact (M.counterfactualWelfare_spec i θ).2 a ha

/-- There exists an outside-option outcome `a ∈ M.outsideFeasible i` whose social welfare equals
`M.counterfactualWelfare i θ`. -/
theorem exists_mem_outsideFeasible_socialWelfare_eq (M : VCGMechanism I α) (i : I)
    (θ : M.TypeProfile) :
    ∃ a ∈ M.outsideFeasible i, M.socialWelfare θ a = M.counterfactualWelfare i θ := by
  obtain ⟨a, ha, heq⟩ := (M.counterfactualWelfare_spec i θ).1
  exact ⟨a, ha, by rw [M.socialWelfare_eq_of_mem_outsideFeasible θ ha, heq]⟩

private lemma sum_erase_agentVal_update (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile)
    (θi : M.TypeSpace i) (a : α) :
    ∑ j ∈ Finset.univ.erase i, M.agentVal j (Function.update θ i θi j) a =
      ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a :=
  Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `Optimization.counterfactualWelfare i` is independent of agent `i`'s reported type. -/
@[simp, grind =]
theorem counterfactualWelfare_update (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile)
    (θi : M.TypeSpace i) :
    M.counterfactualWelfare i (Function.update θ i θi) = M.counterfactualWelfare i θ := by
  obtain ⟨a₁, ha₁, heq₁⟩ := (M.counterfactualWelfare_spec i (Function.update θ i θi)).1
  obtain ⟨a₂, ha₂, heq₂⟩ := (M.counterfactualWelfare_spec i θ).1
  apply le_antisymm
  · rw [← heq₁, sum_erase_agentVal_update]
    exact (M.counterfactualWelfare_spec i θ).2 a₁ ha₁
  · rw [← heq₂, ← sum_erase_agentVal_update M i θ θi a₂]
    exact (M.counterfactualWelfare_spec i (Function.update θ i θi)).2 a₂ ha₂

/-- Clarke pivot monetary transfer to agent `i` under allocation rule `alloc` and reported type
profile `θ`: the aggregate valuation of the principal and all other agents at `alloc θ` minus the
counterfactual welfare without agent `i`. -/

noncomputable def clarkeTransfer (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) : ℝ :=
  (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
    M.counterfactualWelfare i θ

/-- Definitional unfolding of `Optimization.clarkeTransfer`. -/
theorem clarkeTransfer_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
        M.counterfactualWelfare i θ :=
  rfl

/-- Evaluation of `Optimization.clarkeTransfer`. -/
@[simp, grind =]
theorem clarkeTransfer_apply (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
        M.counterfactualWelfare i θ :=
  rfl

/-- Marginal-contribution decomposition of the Clarke pivot transfer:
`clarkeTransfer alloc i θ = (socialWelfare θ (alloc θ) - counterfactualWelfare i θ) -
agentVal i (θ i) (alloc θ)`. -/
theorem clarkeTransfer_eq_welfare_sub (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.socialWelfare θ (alloc θ) - M.counterfactualWelfare i θ) -
        M.agentVal i (θ i) (alloc θ) := by
  rw [clarkeTransfer_apply, socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ M.agentVal j (θ j) (alloc θ))
      (Finset.mem_univ i)]
  ring

/-- Quasi-linear utility of agent `i` with true type `trueType` when reported profile `reported`
is submitted to `(M, alloc)`. -/

noncomputable def agentUtility (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) : ℝ :=
  M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported)

/-- Definitional unfolding of `Optimization.agentUtility`. -/
theorem agentUtility_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) :
    M.agentUtility alloc i trueType reported =
      M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported) :=
  rfl

/-- Evaluation of `Optimization.agentUtility`. -/
@[simp, grind =]
theorem agentUtility_apply (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) :
    M.agentUtility alloc i trueType reported =
      M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported) :=
  rfl

/-- Fundamental VCG utility identity: agent `i`'s utility under true type `θi` and reported
profile `θhat` equals total social welfare evaluated at `(θhat_{-i}, θi)` on outcome `alloc θhat`
minus the pivot term `counterfactualWelfare i θhat`. -/
theorem agentUtility_eq_mixedWelfare_sub (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility alloc i θi θhat =
      M.socialWelfare (Function.update θhat i θi) (alloc θhat) -
        M.counterfactualWelfare i θhat := by
  rw [agentUtility_apply, clarkeTransfer_apply, socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ M.agentVal j (Function.update θhat i θi j) (alloc θhat)) (Finset.mem_univ i),
    Function.update_self, sum_erase_agentVal_update]
  ring

/-! ### 3. Fundamental VCG theorems: DSIC, allocative efficiency, and individual rationality -/

/-- **Dominant-Strategy Incentive Compatibility (DSIC)** of VCG mechanisms with Clarke pivot
transfers: for any welfare-maximizing allocation rule `alloc`, truthful reporting `θi` maximizes
agent `i`'s utility regardless of other agents' reports `θhat_{-i}`. -/
theorem IsWelfareMaximizing.dsic {M : VCGMechanism I α} {alloc : M.TypeProfile → α}
    (h : M.IsWelfareMaximizing alloc) (i : I) (θi θi' : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility alloc i θi (Function.update θhat i θi') ≤
      M.agentUtility alloc i θi (Function.update θhat i θi) := by
  rw [agentUtility_eq_mixedWelfare_sub, agentUtility_eq_mixedWelfare_sub,
    Function.update_idem, Function.update_idem,
    counterfactualWelfare_update, counterfactualWelfare_update]
  exact sub_le_sub_right
    ((h (Function.update θhat i θi)).2 (alloc (Function.update θhat i θi'))
      (h (Function.update θhat i θi')).1)
    (M.counterfactualWelfare i θhat)

/-- **Allocative Efficiency** of welfare-maximizing VCG mechanisms: for every profile `θ` and
feasible outcome `a ∈ M.feasible`, `M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)`. -/
theorem IsWelfareMaximizing.allocativeEfficiency {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile)
    (a : α) (ha : a ∈ M.feasible) :
    M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ) :=
  (h θ).2 a ha

/-- Extended-real **Allocative Efficiency** of welfare-maximizing VCG mechanisms over all outcomes
`a : α` in `WithBot ℝ`. -/
theorem IsWelfareMaximizing.extendedSocialWelfare_le {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (alloc θ) :=
  ((isWelfareMaximizing_iff_extendedSocialWelfare M alloc).mp h θ).2 a

/-- **Individual Rationality (ex-post participation)** of VCG mechanisms with Clarke pivot
transfers: truthful reporting yields nonnegative utility `0 ≤ agentUtility` for every agent `i`
and every opponent report profile `θhat_{-i}`. -/
theorem IsWelfareMaximizing.individualRationality {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.agentUtility alloc i θi (Function.update θhat i θi) := by
  rw [agentUtility_eq_mixedWelfare_sub, Function.update_idem, counterfactualWelfare_update]
  obtain ⟨a₀, ha₀, heq⟩ :=
    M.exists_mem_outsideFeasible_socialWelfare_eq i (Function.update θhat i θi)
  rw [counterfactualWelfare_update] at heq
  rw [← heq]
  exact sub_nonneg.mpr
    (h.allocativeEfficiency (Function.update θhat i θi) a₀ (M.outsideFeasible_subset i ha₀))

/-- Truthful-profile specialization of `Optimization.IsWelfareMaximizing.individualRationality`:
under any truthful profile `θ`, every agent enjoys nonnegative utility. -/
theorem IsWelfareMaximizing.individualRationality_self {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (i : I) (θ : M.TypeProfile) :
    0 ≤ M.agentUtility alloc i (θ i) θ := by
  simpa [Function.update_eq_self] using h.individualRationality i (θ i) θ

/-- Dominant-strategy incentive compatibility specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_dsic [Nonempty I] (M : VCGMechanism I α) (i : I)
    (θi θi' : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi') ≤
      M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi) :=
  (isWelfareMaximizing_canonicalAlloc M).dsic i θi θi' θhat

/-- Allocative efficiency specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_allocativeEfficiency [Nonempty I] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) (ha : a ∈ M.feasible) :
    M.socialWelfare θ a ≤ M.socialWelfare θ (M.canonicalAlloc θ) :=
  (isWelfareMaximizing_canonicalAlloc M).allocativeEfficiency θ a ha

/-- Extended-real allocative efficiency specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_extendedSocialWelfare_le [Nonempty I] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (M.canonicalAlloc θ) :=
  (isWelfareMaximizing_canonicalAlloc M).extendedSocialWelfare_le θ a

/-- Individual rationality specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_individualRationality [Nonempty I] (M : VCGMechanism I α) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi) :=
  (isWelfareMaximizing_canonicalAlloc M).individualRationality i θi θhat

/-- Truthful-profile individual rationality specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_individualRationality_self [Nonempty I] (M : VCGMechanism I α)
    (i : I) (θ : M.TypeProfile) :
    0 ≤ M.agentUtility M.canonicalAlloc i (θ i) θ :=
  (isWelfareMaximizing_canonicalAlloc M).individualRationality_self i θ

end GeneralVCG

end VCGMechanism

export VCGMechanism (TypeProfile typeProfile_def socialWelfare socialWelfare_def
  socialWelfare_apply extendedSocialWelfare extendedSocialWelfare_def
  extendedSocialWelfare_of_mem extendedSocialWelfare_of_notMem extendedSocialWelfare_apply
  extendedSocialWelfare_le_of_mem feasible_nonempty IsWelfareMaximizing
  isWelfareMaximizing_def isWelfareMaximizing_iff IsWelfareMaximizing.feasible
  isWelfareMaximizing_iff_extendedSocialWelfare canonicalAlloc canonicalAlloc_def
  canonicalAlloc_mem_feasible isWelfareMaximizing_canonicalAlloc counterfactualWelfare
  counterfactualWelfare_def counterfactualWelfare_spec socialWelfare_eq_of_mem_outsideFeasible
  socialWelfare_le_counterfactualWelfare_of_mem exists_mem_outsideFeasible_socialWelfare_eq
  counterfactualWelfare_update clarkeTransfer clarkeTransfer_def clarkeTransfer_apply
  clarkeTransfer_eq_welfare_sub agentUtility agentUtility_def agentUtility_apply
  agentUtility_eq_mixedWelfare_sub IsWelfareMaximizing.dsic
  IsWelfareMaximizing.allocativeEfficiency IsWelfareMaximizing.extendedSocialWelfare_le
  IsWelfareMaximizing.individualRationality IsWelfareMaximizing.individualRationality_self
  canonicalAlloc_dsic canonicalAlloc_allocativeEfficiency
  canonicalAlloc_extendedSocialWelfare_le canonicalAlloc_individualRationality
  canonicalAlloc_individualRationality_self)

/-! ### 4. Reverse procurement auction specialization -/

/-- The finite set of items owned by seller `i : I` under ownership partition `owner : Ω → I`. -/

def sellerItems {I Ω : Type*} [DecidableEq I] [Fintype Ω] (owner : Ω → I) (i : I) : Finset Ω :=
  Finset.univ.filter (fun x ↦ owner x = i)

/-- Definitional unfolding of `Optimization.sellerItems`. -/
theorem sellerItems_def {I Ω : Type*} [DecidableEq I] [Fintype Ω] (owner : Ω → I) (i : I) :
    sellerItems owner i = Finset.univ.filter (fun x ↦ owner x = i) :=
  rfl

/-- Membership characterization for `Optimization.sellerItems`. -/
@[simp, grind =]
theorem mem_sellerItems_iff {I Ω : Type*} [DecidableEq I] [Fintype Ω]
    {owner : Ω → I} {i : I} {x : Ω} :
    x ∈ sellerItems owner i ↔ owner x = i := by
  simp [sellerItems_def]

/-- A reverse procurement auction over finite item set `Ω` partitioned across sellers `I` via
`owner : Ω → I`, with feasible procurement bundles `feasible : Finset (Finset Ω)`, buyer
valuation `buyerVal : Finset Ω → ℝ`, normalized seller cost functions `cost`, and non-pivotal
feasibility ensuring each seller `i` can be excluded by at least one feasible bundle. -/
@[ext]
structure ReverseProcurementVCG (I Ω : Type*) [Fintype I] [DecidableEq I]
    [Fintype Ω] [DecidableEq Ω] where
  /-- Ownership partition assigning each item in `Ω` to a seller in `I`. -/
  owner : Ω → I
  /-- Finite collection of feasible item bundles available for procurement. -/
  feasible : Finset (Finset Ω)
  /-- Buyer's valuation `buyerVal S` for procuring bundle `S`. -/
  buyerVal : Finset Ω → ℝ
  /-- Private cost-type space for each seller `i : I`. -/
  TypeSpace : I → Type*
  /-- Seller `i`'s cost `cost i θi S` for supplying item subset `S`. -/
  cost : ∀ i, TypeSpace i → Finset Ω → ℝ
  /-- Normalization: supplying the empty bundle incurs zero cost. -/
  cost_empty : ∀ i θ, cost i θ ∅ = 0
  /-- Non-pivotal feasibility: for each seller `i`, there exists a feasible bundle disjoint from
  `sellerItems owner i`. -/
  outsideFeasible_nonempty :
    ∀ i, (feasible.filter (fun S ↦ Disjoint S (sellerItems owner i))).Nonempty

namespace ReverseProcurementVCG

section ReverseProcurement

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Items owned by seller `i` in reverse procurement auction `P`. -/
abbrev sellerItems (P : ReverseProcurementVCG I Ω) (i : I) : Finset Ω :=
  Optimization.sellerItems P.owner i

/-- Embedding of a reverse procurement auction `P` into `Optimization.VCGMechanism I (Finset Ω)`,
taking `principalVal := P.buyerVal`, `agentVal i θ S := - P.cost i θ (S ∩ P.sellerItems i)`, and
`outsideFeasible i := P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i))`. -/
abbrev toVCGMechanism (P : ReverseProcurementVCG I Ω) : VCGMechanism I (Finset Ω) where
  feasible := P.feasible
  principalVal := P.buyerVal
  TypeSpace := P.TypeSpace
  agentVal := fun i θ S ↦ - P.cost i θ (S ∩ P.sellerItems i)
  outsideFeasible := fun i ↦ P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i))
  outsideFeasible_subset := fun _ ↦ Finset.filter_subset _ _
  outsideFeasible_nonempty := P.outsideFeasible_nonempty
  agentVal_outside_zero := fun i θ S hS ↦ by
    have hdisj : Disjoint S (P.sellerItems i) := (Finset.mem_filter.mp hS).2
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, P.cost_empty]
    ring

/-- Feasible outcomes of `P.toVCGMechanism` coincide with `P.feasible`. -/
theorem toVCGMechanism_feasible (P : ReverseProcurementVCG I Ω) :
    P.toVCGMechanism.feasible = P.feasible :=
  rfl

/-- Principal valuation of `P.toVCGMechanism` coincides with `P.buyerVal`. -/
theorem toVCGMechanism_principalVal (P : ReverseProcurementVCG I Ω) :
    P.toVCGMechanism.principalVal = P.buyerVal :=
  rfl

/-- Seller `i`'s valuation in `P.toVCGMechanism` is the negated supply cost
`- P.cost i θ (S ∩ P.sellerItems i)`. -/
theorem toVCGMechanism_agentVal (P : ReverseProcurementVCG I Ω)
    (i : I) (θ : P.TypeSpace i) (S : Finset Ω) :
    P.toVCGMechanism.agentVal i θ S = - P.cost i θ (S ∩ P.sellerItems i) :=
  rfl

/-- Outside-option bundles for seller `i` in `P.toVCGMechanism` are feasible bundles disjoint
from `P.sellerItems i`. -/
theorem toVCGMechanism_outsideFeasible (P : ReverseProcurementVCG I Ω) (i : I) :
    P.toVCGMechanism.outsideFeasible i =
      P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i)) :=
  rfl

/-- Profile of private cost types in reverse procurement auction `P`. -/
abbrev TypeProfile (P : ReverseProcurementVCG I Ω) := ∀ i, P.TypeSpace i

/-- Monetary payment from the buyer to seller `i` in reverse procurement auction `P` under
allocation rule `alloc` and reported profile `θhat`, equal to seller `i`'s reported cost for
supplied items `alloc θhat ∩ P.sellerItems i` plus seller `i`'s VCG pivot information rent. -/

noncomputable def procurementPayment (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) : ℝ :=
  P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) +
    (P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
      P.toVCGMechanism.counterfactualWelfare i θhat)

/-- Definitional unfolding of `Optimization.ReverseProcurementVCG.procurementPayment`. -/
theorem procurementPayment_def (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i θhat =
      P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) +
        (P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
          P.toVCGMechanism.counterfactualWelfare i θhat) :=
  rfl

/-- Exact identification of `Optimization.ReverseProcurementVCG.procurementPayment` with the
Clarke pivot transfer of `P.toVCGMechanism`. -/
theorem procurementPayment_eq_clarkeTransfer (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i θhat = P.toVCGMechanism.clarkeTransfer alloc i θhat := by
  rw [procurementPayment_def, P.toVCGMechanism.clarkeTransfer_eq_welfare_sub,
    toVCGMechanism_agentVal]
  ring

/-- Seller `i`'s quasi-linear net utility in reverse procurement auction `P` equals payment
received minus true supply cost. -/
theorem procurement_agentUtility_eq (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I)
    (θi : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.toVCGMechanism.agentUtility alloc i θi θhat =
      P.procurementPayment alloc i θhat - P.cost i θi (alloc θhat ∩ P.sellerItems i) := by
  rw [agentUtility_apply, ← P.procurementPayment_eq_clarkeTransfer, toVCGMechanism_agentVal]
  ring

/-- Dominant-strategy incentive compatibility for reverse procurement VCG auctions: truthful
cost reporting maximizes every seller's net utility `procurementPayment - cost`. -/
theorem procurement_dsic (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θi θi' : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i (Function.update θhat i θi') -
        P.cost i θi (alloc (Function.update θhat i θi') ∩ P.sellerItems i) ≤
      P.procurementPayment alloc i (Function.update θhat i θi) -
        P.cost i θi (alloc (Function.update θhat i θi) ∩ P.sellerItems i) := by
  rw [← P.procurement_agentUtility_eq, ← P.procurement_agentUtility_eq]
  exact h.dsic i θi θi' θhat

/-- Allocative efficiency for reverse procurement VCG auctions: `alloc θ` maximizes net gains
from trade `buyerVal S - ∑ i, cost i (θ i) (S ∩ P.sellerItems i)` over `S ∈ P.feasible`. -/
theorem procurement_allocativeEfficiency (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc)
    (θ : P.TypeProfile) (S : Finset Ω) (hS : S ∈ P.feasible) :
    P.buyerVal S - ∑ i, P.cost i (θ i) (S ∩ P.sellerItems i) ≤
      P.buyerVal (alloc θ) - ∑ i, P.cost i (θ i) (alloc θ ∩ P.sellerItems i) := by
  have hle := h.allocativeEfficiency θ S hS
  rw [VCGMechanism.socialWelfare_apply, VCGMechanism.socialWelfare_apply] at hle
  simp only [Finset.sum_neg_distrib, ← sub_eq_add_neg] at hle
  exact hle

/-- Individual rationality for reverse procurement VCG auctions: when seller `i` reports
truthfully, the procurement payment covers seller `i`'s true supply cost. -/
theorem procurement_individualRationality (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θi : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.cost i θi (alloc (Function.update θhat i θi) ∩ P.sellerItems i) ≤
      P.procurementPayment alloc i (Function.update θhat i θi) := by
  have hir := h.individualRationality i θi θhat
  rw [P.procurement_agentUtility_eq] at hir
  exact sub_nonneg.mp hir

/-- Truthful-profile individual rationality for reverse procurement VCG auctions: under any
truthful profile `θ`, seller `i`'s procurement payment covers seller `i`'s true supply cost. -/
theorem procurement_individualRationality_self (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I) (θ : P.TypeProfile) :
    P.cost i (θ i) (alloc θ ∩ P.sellerItems i) ≤ P.procurementPayment alloc i θ := by
  simpa [Function.update_eq_self] using P.procurement_individualRationality h i (θ i) θ

/-- Non-negativity of VCG information rent in reverse procurement auctions: for every reported
profile `θhat` and seller `i`, the marginal welfare contribution
`socialWelfare θhat (alloc θhat) - counterfactualWelfare i θhat` is non-negative. -/
theorem procurement_informationRent_nonneg (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile) :
    0 ≤ P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
      P.toVCGMechanism.counterfactualWelfare i θhat := by
  have hir := h.individualRationality_self i θhat
  rw [P.procurement_agentUtility_eq, procurementPayment_def] at hir
  linarith

/-- In any welfare-maximizing reverse procurement VCG auction, the payment to seller `i` is at
least seller `i`'s reported supply cost. -/
theorem procurement_reportedCost_le_payment (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile) :
    P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) ≤ P.procurementPayment alloc i θhat := by
  rw [procurementPayment_def]
  linarith [P.procurement_informationRent_nonneg h i θhat]

/-- Whenever seller `i`'s reported supply cost is non-negative, the reverse procurement VCG
payment is non-negative. -/
theorem procurementPayment_nonneg (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile)
    (hcost : 0 ≤ P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i)) :
    0 ≤ P.procurementPayment alloc i θhat :=
  hcost.trans (P.procurement_reportedCost_le_payment h i θhat)

end ReverseProcurement

end ReverseProcurementVCG

export ReverseProcurementVCG (toVCGMechanism toVCGMechanism_feasible
  toVCGMechanism_principalVal toVCGMechanism_agentVal toVCGMechanism_outsideFeasible
  procurementPayment procurementPayment_def procurementPayment_eq_clarkeTransfer
  procurement_agentUtility_eq procurement_dsic procurement_allocativeEfficiency
  procurement_individualRationality procurement_individualRationality_self
  procurement_informationRent_nonneg procurement_reportedCost_le_payment
  procurementPayment_nonneg)

/-! ### 5. Concrete two-seller reverse procurement witness -/

private lemma fin2_sum (f : Fin 2 → ℝ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  simp [Fin.sum_univ_succ]

/-- Non-degenerate two-seller reverse procurement auction witness on `I = Fin 2` and `Ω = Fin 2`:
seller `i` owns item `i`, all bundles are feasible, the complementary buyer valuation is `12` for
both items and `5 * S.card` for proper subsets, and seller `i` has marginal supply cost `θi`. -/

def twoSellerProcurementWitness : ReverseProcurementVCG (Fin 2) (Fin 2) where
  owner := id
  feasible := Finset.univ
  buyerVal := fun S ↦ if S.card = 2 then 12 else 5 * (S.card : ℝ)
  TypeSpace := fun _ ↦ ℝ
  cost := fun i c S ↦ if i ∈ S then c else 0
  cost_empty := fun i _ ↦ by simp
  outsideFeasible_nonempty := fun i ↦
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _⟩⟩

/-- Benchmark non-negative marginal cost profile `(2, 3)` for `twoSellerProcurementWitness`. -/

def twoSellerCostProfile : twoSellerProcurementWitness.TypeProfile :=
  fun i ↦ (if i = 0 then 2 else 3 : ℝ)

/-- All bundle costs under `twoSellerCostProfile` are non-negative. -/
theorem twoSellerProcurementWitness_cost_nonneg (i : Fin 2) (S : Finset (Fin 2)) :
    0 ≤ twoSellerProcurementWitness.cost i (twoSellerCostProfile i) S := by
  fin_cases i <;> dsimp [twoSellerProcurementWitness, twoSellerCostProfile] <;>
    split_ifs <;> norm_num

private lemma fin2_subset_cases (S : Finset (Fin 2)) :
    S = Finset.univ ∨ S = {0} ∨ S = {1} ∨ S = ∅ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]

private lemma twoSellerProcurementWitness_socialWelfare_univ :
    twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile
      Finset.univ = 7 := by
  rw [VCGMechanism.socialWelfare_apply, fin2_sum]
  simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
  norm_num

private lemma twoSellerProcurementWitness_socialWelfare_lt_of_ne_univ {S : Finset (Fin 2)}
    (hS : S ≠ Finset.univ) :
    twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile S < 7 := by
  rcases fin2_subset_cases S with rfl | rfl | rfl | rfl
  · exact absurd rfl hS
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
    norm_num
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
    norm_num
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]

/-- Any welfare-maximizing allocation on `twoSellerProcurementWitness` at `twoSellerCostProfile`
procures the grand bundle `Finset.univ = {0, 1}`. -/
theorem twoSellerProcurementWitness_alloc_eq
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc) :
    alloc twoSellerCostProfile = Finset.univ := by
  by_contra hne
  have hlt := twoSellerProcurementWitness_socialWelfare_lt_of_ne_univ hne
  have hle := h.allocativeEfficiency twoSellerCostProfile Finset.univ (Finset.mem_univ _)
  rw [twoSellerProcurementWitness_socialWelfare_univ] at hle
  linarith

private lemma twoSellerProcurementWitness_counterfactualWelfare_eq (i : Fin 2) :
    twoSellerProcurementWitness.toVCGMechanism.counterfactualWelfare i twoSellerCostProfile =
      if i = 0 then 2 else 3 := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have herase : Finset.univ.erase i = ({j} : Finset (Fin 2)) := by fin_cases i <;> decide
  apply le_antisymm
  · obtain ⟨S, hS, heq⟩ :=
      (VCGMechanism.counterfactualWelfare_spec twoSellerProcurementWitness.toVCGMechanism i
        twoSellerCostProfile).1
    have hi : i ∉ S := fun hmem ↦
      Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2 hmem (mem_sellerItems_iff.mpr rfl)
    rw [← heq, herase, Finset.sum_singleton]
    rcases fin2_subset_cases S with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems, j] at hi ⊢ <;>
      norm_num
  · have hmem : ({j} : Finset (Fin 2)) ∈
        twoSellerProcurementWitness.toVCGMechanism.outsideFeasible i := by
      rw [ReverseProcurementVCG.toVCGMechanism_outsideFeasible, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx hown ↦ ?_⟩
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact hij (mem_sellerItems_iff.mp hown).symm
    have hle :=
      (VCGMechanism.counterfactualWelfare_spec twoSellerProcurementWitness.toVCGMechanism i
        twoSellerCostProfile).2 {j} hmem
    have hval : twoSellerProcurementWitness.toVCGMechanism.principalVal {j} +
        ∑ k ∈ Finset.univ.erase i,
          twoSellerProcurementWitness.toVCGMechanism.agentVal k
            (twoSellerCostProfile k) {j} = if i = 0 then 2 else 3 := by
      rw [herase, Finset.sum_singleton]
      fin_cases i <;>
        simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems, j] <;>
        norm_num
    linarith

/-- Both sellers earn strictly positive VCG information rent (`5` for seller `0` and `4` for
seller `1`) in `twoSellerProcurementWitness` at `twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_positive_informationRent
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc)
    (i : Fin 2) :
    0 < twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile
        (alloc twoSellerCostProfile) -
      twoSellerProcurementWitness.toVCGMechanism.counterfactualWelfare i twoSellerCostProfile := by
  rw [twoSellerProcurementWitness_alloc_eq h, twoSellerProcurementWitness_socialWelfare_univ,
    twoSellerProcurementWitness_counterfactualWelfare_eq]
  fin_cases i <;> norm_num

/-- Exact VCG procurement payments `(7, 7)` for both sellers in `twoSellerProcurementWitness` at
`twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_payment_eq
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc) :
    twoSellerProcurementWitness.procurementPayment alloc 0 twoSellerCostProfile = 7 ∧
      twoSellerProcurementWitness.procurementPayment alloc 1 twoSellerCostProfile = 7 := by
  have halloc := twoSellerProcurementWitness_alloc_eq h
  refine ⟨?_, ?_⟩
  · rw [ReverseProcurementVCG.procurementPayment_def, halloc,
      twoSellerProcurementWitness_socialWelfare_univ,
      twoSellerProcurementWitness_counterfactualWelfare_eq]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
  · rw [ReverseProcurementVCG.procurementPayment_def, halloc,
      twoSellerProcurementWitness_socialWelfare_univ,
      twoSellerProcurementWitness_counterfactualWelfare_eq]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]

/-- Every seller's VCG procurement payment strictly exceeds their incurred supply cost in
`twoSellerProcurementWitness` at `twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_cost_lt_payment
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc)
    (i : Fin 2) :
    twoSellerProcurementWitness.cost i (twoSellerCostProfile i)
        (alloc twoSellerCostProfile ∩ twoSellerProcurementWitness.sellerItems i) <
      twoSellerProcurementWitness.procurementPayment alloc i twoSellerCostProfile := by
  rw [ReverseProcurementVCG.procurementPayment_def]
  linarith [twoSellerProcurementWitness_positive_informationRent h i]
end VCGCore

namespace QuasilinearCore
/-!
# Quasilinear Mechanism Design, Vickrey–Clarke–Groves Mechanisms, and the Clarke Pivot Rule

This module develops the theory of direct revelation mechanisms under quasilinear preferences over
arbitrary outcome spaces $\alpha$ and agent index types $\iota$ (Vickrey 1961; Clarke 1971;
Groves 1973; Green–Laffont 1977; Nisan–Ronen 2001). All results are proved under standard Lean
axioms.

- **Quasilinear direct revelation mechanisms**: quasilinear utility (`quasilinearUtility`),
  dominant-strategy incentive compatibility on product domains and on the full valuation space
  (`IsDSICOn`, `IsDSIC`), ex-post individual rationality (`IsExPostIROn`, `IsExPostIR`),
  truthful-profile equivalences, and domain monotonicity.
- **Welfare maximization and VCG mechanisms**: utilitarian social-welfare maximization
  (`MaximizesWelfareOn`, `MaximizesWelfare`), Groves payment schemes (`grovesPayment`), VCG
  mechanisms (`IsVCGMechanismOn`, `IsVCGMechanism`), and **Groves' truthfulness theorem**
  (`isDSICOn_of_isVCGMechanismOn`, `isDSIC_of_isVCGMechanism`).
- **Clarke pivot rule and sharpness**: the Clarke externality pivot (`clarkePivot`) and payment
  rule (`clarkePayment`) over finite nonempty outcome spaces, unconditional payment nonnegativity
  (`clarkePayment_nonneg`), DSIC (`isDSICOn_clarkePayment`, `isDSIC_clarkePayment`), nonnegative
  valuation ex-post IR (`isExPostIROn_clarkePayment`), canonical welfare maximization
  (`welfareMaximizer`), and sharpness counterexamples (`not_isDSICOn_zero_of_maximizesWelfareOn`,
  `not_isDSIC_zero_of_maximizesWelfare`, `not_isExPostIR_clarkePayment`).

## Main declarations

- `MechanismDesign.quasilinearUtility`, `MechanismDesign.IsDSICOn`, `MechanismDesign.IsDSIC`,
  `MechanismDesign.IsExPostIROn`, `MechanismDesign.IsExPostIR`.
- `MechanismDesign.MaximizesWelfareOn`, `MechanismDesign.MaximizesWelfare`,
  `MechanismDesign.grovesPayment`, `MechanismDesign.IsVCGMechanismOn`,
  `MechanismDesign.IsVCGMechanism`, `MechanismDesign.isDSICOn_of_isVCGMechanismOn`,
  `MechanismDesign.isDSIC_of_isVCGMechanism`.
- `MechanismDesign.clarkePivot`, `MechanismDesign.clarkePayment`,
  `MechanismDesign.clarkePayment_nonneg`, `MechanismDesign.isDSICOn_clarkePayment`,
  `MechanismDesign.isDSIC_clarkePayment`, `MechanismDesign.isExPostIROn_clarkePayment`.
- `MechanismDesign.welfareMaximizer`, `MechanismDesign.maximizesWelfare_welfareMaximizer`,
  `MechanismDesign.not_isDSICOn_zero_of_maximizesWelfareOn`,
  `MechanismDesign.not_isDSIC_zero_of_maximizesWelfare`,
  `MechanismDesign.not_isExPostIR_clarkePayment`.
-/




/-! ### Quasilinear utility, DSIC, and ex-post individual rationality -/

section QuasilinearMechanism

variable {ι α : Type*}

/-- Quasilinear utility $v_i(f(b)) - p_i(b)$ of agent $i$ with true valuation
$v_i : \alpha \to \mathbb{R}$ at reported profile $b : \iota \to \alpha \to \mathbb{R}$ under
allocation rule $f$ and payment rule $p$. -/
def quasilinearUtility (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) : ℝ :=
  v_i (f b) - p b i

theorem quasilinearUtility_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f p v_i b i = v_i (f b) - p b i := by
  rfl

@[simp, grind =]
theorem quasilinearUtility_apply (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f p v_i b i = v_i (f b) - p b i := by
  rfl

/-- Dominant-strategy incentive compatibility (DSIC / truthfulness) of mechanism $(f, p)$ on the
product valuation domain $\prod_{i \in \iota} V_i$: for every agent $i$, true valuation
$v_i \in V_i$, admissible bid profile $b \in \prod_j V_j$, and unilateral report $b'_i \in V_i$,
truthful reporting $(v_i, b_{-i})$ achieves at least the utility of $(b'_i, b_{-i})$. -/
def IsDSICOn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
    ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
      ∀ b'_i ∈ V i,
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isDSICOn_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsDSICOn f p V =
      (∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          ∀ b'_i ∈ V i,
            quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
              quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsDSICOn; congr!

@[grind =]
theorem isDSICOn_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsDSICOn f p V ↔
      ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          ∀ b'_i ∈ V i,
            quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
              quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isDSICOn_def f p V)

/-- Truthful-profile reformulation of `IsDSICOn`: $(f, p)$ is DSIC on $\prod_j V_j$ if and only if
no agent $i$ can strictly gain by unilaterally deviating from a truthful profile $v \in \prod_j V_j$
to another valuation $b'_i \in V_i$. -/
theorem isDSICOn_iff_forall_profile [DecidableEq ι] {f : (ι → α → ℝ) → α}
    {p : (ι → α → ℝ) → ι → ℝ} {V : ι → Set (α → ℝ)} :
    IsDSICOn f p V ↔
      ∀ v : ι → α → ℝ, (∀ j, v j ∈ V j) →
        ∀ (i : ι), ∀ b'_i ∈ V i,
          quasilinearUtility f p (v i) (Function.update v i b'_i) i ≤
            quasilinearUtility f p (v i) v i := by
  rw [isDSICOn_iff]
  refine ⟨fun h v hv i b'_i hb' ↦ ?_, fun h i v_i hv_i b hb b'_i hb' ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv b'_i hb'
  · have hmem : ∀ j, Function.update b i v_i j ∈ V j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using hv_i
      · simpa only [Function.update_of_ne hne] using hb j
    simpa only [Function.update_self, Function.update_idem] using
      h (Function.update b i v_i) hmem i b'_i hb'

/-- Domain monotonicity of `IsDSICOn`: restricting admissible valuation sets preserves DSIC. -/
theorem IsDSICOn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (h : IsDSICOn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsDSICOn f p V₁ := by
  classical
  rw [isDSICOn_iff] at h ⊢
  exact fun i v_i hv_i b hb b'_i hb' ↦
    h i v_i (hsub i hv_i) b (fun j ↦ hsub j (hb j)) b'_i (hsub i hb')

/-- Unrestricted dominant-strategy incentive compatibility (DSIC / truthfulness) of mechanism
$(f, p)$ across all valuations in $\mathbb{R}^\alpha$. -/
def IsDSIC (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
    quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
      quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isDSIC_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsDSIC f p =
      (∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsDSIC; congr!

@[grind =]
theorem isDSIC_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSIC f p ↔
      ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isDSIC_def f p)

@[simp]
theorem isDSICOn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSICOn f p (fun _ ↦ Set.univ) ↔ IsDSIC f p := by
  classical
  simp only [isDSICOn_iff, Set.mem_univ, forall_const, isDSIC_iff]

/-- Truthful-profile reformulation of unrestricted `IsDSIC`. -/
theorem isDSIC_iff_forall_profile [DecidableEq ι] {f : (ι → α → ℝ) → α}
    {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSIC f p ↔
      ∀ (v : ι → α → ℝ) (i : ι) (b'_i : α → ℝ),
        quasilinearUtility f p (v i) (Function.update v i b'_i) i ≤
          quasilinearUtility f p (v i) v i := by
  rw [← isDSICOn_univ_iff, isDSICOn_iff_forall_profile]
  simp only [Set.mem_univ, forall_const]

/-- Unrestricted `IsDSIC` implies `IsDSICOn` on every valuation domain $V$. -/
theorem IsDSIC.isDSICOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (h : IsDSIC f p) (V : ι → Set (α → ℝ)) : IsDSICOn f p V :=
  (isDSICOn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

/-- Ex-post individual rationality (voluntary participation) of mechanism $(f, p)$ on the product
valuation domain $\prod_{i \in \iota} V_i$: truthful reporting guarantees nonnegative quasilinear
utility against all admissible rival bid profiles. -/
def IsExPostIROn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
    ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
      0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isExPostIROn_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsExPostIROn f p V =
      (∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsExPostIROn; congr!

@[grind =]
theorem isExPostIROn_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsExPostIROn f p V ↔
      ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isExPostIROn_def f p V)

/-- Truthful-profile reformulation of `IsExPostIROn`: $(f, p)$ is ex-post individually rational on
$\prod_j V_j$ if and only if $0 \le u_i(v_i, v)$ for every profile $v \in \prod_j V_j$ and agent
$i$. -/
theorem isExPostIROn_iff_forall_profile {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsExPostIROn f p V ↔
      ∀ v : ι → α → ℝ, (∀ j, v j ∈ V j) →
        ∀ i : ι, 0 ≤ quasilinearUtility f p (v i) v i := by
  classical
  rw [isExPostIROn_iff]
  refine ⟨fun h v hv i ↦ ?_, fun h i v_i hv_i b hb ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv
  · have hmem : ∀ j, Function.update b i v_i j ∈ V j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using hv_i
      · simpa only [Function.update_of_ne hne] using hb j
    simpa only [Function.update_self] using h (Function.update b i v_i) hmem i

/-- Domain monotonicity of `IsExPostIROn`: restricting admissible valuation sets preserves ex-post
individual rationality. -/
theorem IsExPostIROn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (h : IsExPostIROn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsExPostIROn f p V₁ := by
  rw [isExPostIROn_iff_forall_profile] at h ⊢
  exact fun v hv i ↦ h v (fun j ↦ hsub j (hv j)) i

/-- Unrestricted ex-post individual rationality across all valuations in $\mathbb{R}^\alpha$. -/
def IsExPostIR (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
    0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isExPostIR_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsExPostIR f p =
      (∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
        0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsExPostIR; congr!

@[grind =]
theorem isExPostIR_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIR f p ↔
      ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
        0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isExPostIR_def f p)

@[simp]
theorem isExPostIROn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIROn f p (fun _ ↦ Set.univ) ↔ IsExPostIR f p := by
  classical
  simp only [isExPostIROn_iff, Set.mem_univ, forall_const, isExPostIR_iff]

/-- Truthful-profile reformulation of unrestricted `IsExPostIR`. -/
theorem isExPostIR_iff_forall_profile {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIR f p ↔ ∀ (v : ι → α → ℝ) (i : ι), 0 ≤ quasilinearUtility f p (v i) v i := by
  rw [← isExPostIROn_univ_iff, isExPostIROn_iff_forall_profile]
  simp only [Set.mem_univ, forall_const]

/-- Unrestricted `IsExPostIR` implies `IsExPostIROn` on every valuation domain $V$. -/
theorem IsExPostIR.isExPostIROn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (h : IsExPostIR f p) (V : ι → Set (α → ℝ)) : IsExPostIROn f p V :=
  (isExPostIROn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

end QuasilinearMechanism

/-! ### Utilitarian welfare maximization, Groves payments, and VCG truthfulness -/

section WelfareAndVCG

variable {ι α : Type*} [Fintype ι]

/-- Allocation rule $f$ maximizes utilitarian social welfare on $\prod_{i \in \iota} V_i$ if
$\sum_{i \in \iota} b_i(a) \le \sum_{i \in \iota} b_i(f(b))$ for every admissible profile
$b \in \prod_i V_i$ and candidate outcome $a \in \alpha$. -/
def MaximizesWelfareOn (f : (ι → α → ℝ) → α) (V : ι → Set (α → ℝ)) : Prop :=
  ∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)

theorem maximizesWelfareOn_def (f : (ι → α → ℝ) → α) (V : ι → Set (α → ℝ)) :
    MaximizesWelfareOn f V =
      (∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)) := by
  rfl

@[grind =]
theorem maximizesWelfareOn_iff {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)} :
    MaximizesWelfareOn f V ↔
      ∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b) :=
  Iff.rfl

/-- Domain monotonicity of `MaximizesWelfareOn`. -/
theorem MaximizesWelfareOn.mono {f : (ι → α → ℝ) → α} {V₁ V₂ : ι → Set (α → ℝ)}
    (h : MaximizesWelfareOn f V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) : MaximizesWelfareOn f V₁ :=
  fun b hb a ↦ h b (fun i ↦ hsub i (hb i)) a

/-- Unrestricted utilitarian social-welfare maximization across all valuation profiles
$b : \iota \to \alpha \to \mathbb{R}$. -/
def MaximizesWelfare (f : (ι → α → ℝ) → α) : Prop :=
  ∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)

theorem maximizesWelfare_def (f : (ι → α → ℝ) → α) :
    MaximizesWelfare f = (∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)) := by
  rfl

@[grind =]
theorem maximizesWelfare_iff {f : (ι → α → ℝ) → α} :
    MaximizesWelfare f ↔ ∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b) :=
  Iff.rfl

@[simp]
theorem maximizesWelfareOn_univ_iff {f : (ι → α → ℝ) → α} :
    MaximizesWelfareOn f (fun _ ↦ Set.univ) ↔ MaximizesWelfare f := by
  simp only [maximizesWelfareOn_iff, Set.mem_univ, forall_const, maximizesWelfare_iff]

/-- Unrestricted `MaximizesWelfare` implies `MaximizesWelfareOn` on every valuation domain $V$. -/
theorem MaximizesWelfare.maximizesWelfareOn {f : (ι → α → ℝ) → α} (h : MaximizesWelfare f)
    (V : ι → Set (α → ℝ)) : MaximizesWelfareOn f V :=
  fun b _ a ↦ h b a

/-- Groves payment rule $p_i(b) = h_i(b_{-i}) - \sum_{j \ne i} b_j(f(b))$ associated with
allocation rule $f$ and pivot functions $h_i$ depending only on the other agents' valuations
$b_{-i}$. -/
noncomputable def grovesPayment (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) : ℝ := by
  classical
  exact h i (fun j ↦ b j.1) - ∑ j ∈ Finset.univ.erase i, b j (f b)

theorem grovesPayment_def [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) :
    grovesPayment f h b i = h i (fun j ↦ b j.1) - ∑ j ∈ Finset.univ.erase i, b j (f b) := by
  unfold grovesPayment; congr!

@[grind =]
theorem grovesPayment_apply [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) :
    grovesPayment f h b i = h i (fun j ↦ b j.1) - ∑ j ∈ Finset.univ.erase i, b j (f b) :=
  grovesPayment_def f h b i

/-- Payoff alignment identity for Groves payments: agent $i$'s quasilinear utility equals total
reported-plus-true welfare $v_i(f(b)) + \sum_{j \ne i} b_j(f(b))$ minus the rival-only baseline
$h_i(b_{-i})$. -/
theorem quasilinearUtility_grovesPayment [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f (grovesPayment f h) v_i b i =
      (v_i (f b) + ∑ j ∈ Finset.univ.erase i, b j (f b)) - h i (fun j ↦ b j.1) := by
  rw [quasilinearUtility_apply, grovesPayment_apply]; ring

/-- A mechanism $(f, p)$ is a *Vickrey–Clarke–Groves (VCG) mechanism* on $\prod_{i \in \iota} V_i$
if $f$ maximizes utilitarian welfare on $\prod_i V_i$ and $p$ agrees on $\prod_i V_i$ with a Groves
payment rule for some family of pivot functions $h$. -/
def IsVCGMechanismOn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop :=
  MaximizesWelfareOn f V ∧
    ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
      ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i

theorem isVCGMechanismOn_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsVCGMechanismOn f p V =
      (MaximizesWelfareOn f V ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
          ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i) := by
  rfl

@[grind =]
theorem isVCGMechanismOn_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsVCGMechanismOn f p V ↔
      MaximizesWelfareOn f V ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
          ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i :=
  Iff.rfl

/-- Every VCG mechanism on $V$ maximizes utilitarian welfare on $V$. -/
theorem IsVCGMechanismOn.maximizesWelfareOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V) : MaximizesWelfareOn f V :=
  hvcg.1

/-- Domain monotonicity of `IsVCGMechanismOn`. -/
theorem IsVCGMechanismOn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsVCGMechanismOn f p V₁ := by
  rcases hvcg with ⟨hf, h, hp⟩
  exact ⟨hf.mono hsub, h, fun b hb i ↦ hp b (fun j ↦ hsub j (hb j)) i⟩

/-- Pairing a welfare-maximizing allocation rule on $V$ with any Groves payment rule yields a VCG
mechanism on $V$. -/
theorem isVCGMechanismOn_grovesPayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsVCGMechanismOn f (grovesPayment f h) V :=
  ⟨hf, h, fun _ _ _ ↦ rfl⟩

/-- Unrestricted VCG mechanism across all valuation profiles in $(\mathbb{R}^\alpha)^\iota$. -/
def IsVCGMechanism (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop :=
  MaximizesWelfare f ∧ ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h

theorem isVCGMechanism_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsVCGMechanism f p =
      (MaximizesWelfare f ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h) := by
  rfl

@[grind =]
theorem isVCGMechanism_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsVCGMechanism f p ↔
      MaximizesWelfare f ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h :=
  Iff.rfl

/-- Every unrestricted VCG mechanism maximizes utilitarian welfare. -/
theorem IsVCGMechanism.maximizesWelfare {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) : MaximizesWelfare f :=
  hvcg.1

@[simp]
theorem isVCGMechanismOn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsVCGMechanismOn f p (fun _ ↦ Set.univ) ↔ IsVCGMechanism f p := by
  simp only [isVCGMechanismOn_iff, maximizesWelfareOn_univ_iff, Set.mem_univ, forall_const,
    isVCGMechanism_iff, funext_iff]

/-- Every unrestricted VCG mechanism restricts to a VCG mechanism on any valuation domain $V$. -/
theorem IsVCGMechanism.isVCGMechanismOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) (V : ι → Set (α → ℝ)) : IsVCGMechanismOn f p V :=
  (isVCGMechanismOn_univ_iff.mpr hvcg).mono fun _ _ _ ↦ trivial

/-- Pairing an unrestricted welfare-maximizing allocation rule with any Groves payment rule yields
an unrestricted VCG mechanism. -/
theorem isVCGMechanism_grovesPayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsVCGMechanism f (grovesPayment f h) :=
  ⟨hf, h, rfl⟩

/-- **Groves' Truthfulness Theorem (restricted valuation domains)**: every VCG mechanism $(f, p)$
on $\prod_{i \in \iota} V_i$ is dominant-strategy incentive compatible on
$\prod_{i \in \iota} V_i$. -/
theorem isDSICOn_of_isVCGMechanismOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V) : IsDSICOn f p V := by
  classical
  rcases hvcg with ⟨hf, h, hp⟩
  rw [isDSICOn_iff]
  intro i v_i hv_i b hb b'_i hb'_i
  let bTrue := Function.update b i v_i
  let bDev := Function.update b i b'_i
  have hbTrue : ∀ j, bTrue j ∈ V j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bTrue, Function.update_self] using hv_i
    · simpa only [bTrue, Function.update_of_ne hne] using hb j
  have hbDev : ∀ j, bDev j ∈ V j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bDev, Function.update_self] using hb'_i
    · simpa only [bDev, Function.update_of_ne hne] using hb j
  have hsubTrue : (fun j : {j : ι // j ≠ i} ↦ bTrue j.1) = fun j ↦ b j.1 := by
    ext j a; exact congr_fun (Function.update_of_ne j.2 v_i b) a
  have hsubDev : (fun j : {j : ι // j ≠ i} ↦ bDev j.1) = fun j ↦ b j.1 := by
    ext j a; exact congr_fun (Function.update_of_ne j.2 b'_i b) a
  have hsumTrue : v_i (f bTrue) + ∑ j ∈ Finset.univ.erase i, bTrue j (f bTrue) =
      ∑ j : ι, bTrue j (f bTrue) := by
    have hi : v_i (f bTrue) = bTrue i (f bTrue) := by simp only [bTrue, Function.update_self]
    rw [hi, Finset.add_sum_erase Finset.univ (fun j ↦ bTrue j (f bTrue)) (Finset.mem_univ i)]
  have hsumDev : v_i (f bDev) + ∑ j ∈ Finset.univ.erase i, bDev j (f bDev) =
      ∑ j : ι, bTrue j (f bDev) := by
    have hi : v_i (f bDev) = bTrue i (f bDev) := by simp only [bTrue, Function.update_self]
    have herase : ∑ j ∈ Finset.univ.erase i, bDev j (f bDev) =
        ∑ j ∈ Finset.univ.erase i, bTrue j (f bDev) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [bDev, bTrue, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hi, herase,
      Finset.add_sum_erase Finset.univ (fun j ↦ bTrue j (f bDev)) (Finset.mem_univ i)]
  rw [quasilinearUtility_apply, hp bDev hbDev i, grovesPayment_apply, hsubDev,
    quasilinearUtility_apply, hp bTrue hbTrue i, grovesPayment_apply, hsubTrue]
  have hwelf : ∑ j : ι, bTrue j (f bDev) ≤ ∑ j : ι, bTrue j (f bTrue) := hf bTrue hbTrue (f bDev)
  linarith

/-- **Groves' Truthfulness Theorem**: every unrestricted VCG mechanism $(f, p)$ is
dominant-strategy incentive compatible across all valuation profiles. -/
theorem isDSIC_of_isVCGMechanism {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) : IsDSIC f p :=
  isDSICOn_univ_iff.mp (isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_univ_iff.mpr hvcg))

/-- Any Groves payment rule paired with a welfare-maximizing allocation on $V$ is DSIC on $V$. -/
theorem isDSICOn_grovesPayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsDSICOn f (grovesPayment f h) V :=
  isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_grovesPayment hf h)

/-- Any Groves payment rule paired with an unrestricted welfare-maximizing allocation is DSIC. -/
theorem isDSIC_grovesPayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsDSIC f (grovesPayment f h) :=
  isDSIC_of_isVCGMechanism (isVCGMechanism_grovesPayment hf h)

end WelfareAndVCG

/-! ### Clarke pivot payment rule, nonnegativity, and ex-post individual rationality -/

section ClarkePivot

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]

/-- The *Clarke pivot function* $h_i^{\mathrm{C}}(b_{-i}) = \max_{a \in \alpha} \sum_{j \ne i}
b_j(a)$ over a finite nonempty outcome space $\alpha$, measuring the maximum utilitarian welfare
attainable by the coalition $\iota \setminus \{i\}$ without agent $i$. -/
noncomputable def clarkePivot (i : ι) (b_other : {j : ι // j ≠ i} → α → ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j : {j : ι // j ≠ i}, b_other j a)

theorem clarkePivot_def [DecidableEq ι] (i : ι) (b_other : {j : ι // j ≠ i} → α → ℝ) :
    clarkePivot i b_other =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j : {j : ι // j ≠ i}, b_other j a) := by
  unfold clarkePivot; congr!

/-- Evaluating `clarkePivot` on the restricted profile $j \mapsto b_j$ equals
$\max_{a \in \alpha} \sum_{j \in \mathrm{univ}.\mathrm{erase}(i)} b_j(a)$. -/
theorem clarkePivot_restrict_eq [DecidableEq ι] (b : ι → α → ℝ) (i : ι) :
    clarkePivot i (fun j : {j : ι // j ≠ i} ↦ b j.1) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) := by
  rw [clarkePivot_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.erase i)
    (fun j ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) (fun j ↦ b j a)]

/-- The *Clarke pivot payment rule* $p_i^{\mathrm{C}}(b) = \max_{a \in \alpha} \sum_{j \ne i} b_j(a)
- \sum_{j \ne i} b_j(f(b))$, defined as the Groves payment rule with `clarkePivot`. -/
noncomputable def clarkePayment (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) : ℝ :=
  grovesPayment f clarkePivot b i

/-- Representation of `clarkePayment` as `grovesPayment` with `clarkePivot`. -/
theorem clarkePayment_eq_grovesPayment (f : (ι → α → ℝ) → α) :
    clarkePayment f = grovesPayment f clarkePivot := by
  rfl

theorem clarkePayment_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    clarkePayment f b i =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) -
        ∑ j ∈ Finset.univ.erase i, b j (f b) := by
  rw [clarkePayment, grovesPayment_apply, clarkePivot_restrict_eq]

@[grind =]
theorem clarkePayment_apply [DecidableEq ι] (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    clarkePayment f b i =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) -
        ∑ j ∈ Finset.univ.erase i, b j (f b) :=
  clarkePayment_def f b i

/-- **Unconditional nonnegativity (no-deficit / non-subsidy) of Clarke payments**: for *every*
allocation rule $f$, profile $b$, and agent $i$, the Clarke payment satisfies
$0 \le p_i^{\mathrm{C}}(b)$. -/
theorem clarkePayment_nonneg (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    0 ≤ clarkePayment f b i := by
  classical
  rw [clarkePayment_apply, sub_nonneg]
  exact Finset.le_sup' (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) (Finset.mem_univ (f b))

/-- Pairing a welfare-maximizing allocation rule on $V$ with `clarkePayment` yields a VCG
mechanism on $V$. -/
theorem isVCGMechanismOn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) : IsVCGMechanismOn f (clarkePayment f) V :=
  isVCGMechanismOn_grovesPayment hf clarkePivot

/-- Pairing an unrestricted welfare-maximizing allocation rule with `clarkePayment` yields an
unrestricted VCG mechanism. -/
theorem isVCGMechanism_clarkePayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) :
    IsVCGMechanism f (clarkePayment f) :=
  isVCGMechanism_grovesPayment hf clarkePivot

/-- Every welfare-maximizing allocation rule on $V$ paired with `clarkePayment` is DSIC on $V$. -/
theorem isDSICOn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) : IsDSICOn f (clarkePayment f) V :=
  isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_clarkePayment hf)

/-- Every unrestricted welfare-maximizing allocation rule paired with `clarkePayment` is DSIC. -/
theorem isDSIC_clarkePayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) :
    IsDSIC f (clarkePayment f) :=
  isDSIC_of_isVCGMechanism (isVCGMechanism_clarkePayment hf)

/-- **Ex-post individual rationality of the Clarke pivot mechanism**: when $f$ maximizes utilitarian
welfare on $V$ and every admissible valuation in $V$ is pointwise nonnegative on $\alpha$, the
Clarke mechanism $(f, p^{\mathrm{C}})$ is ex-post individually rational on $V$. -/
theorem isExPostIROn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (hnonneg : ∀ (i : ι), ∀ v_i ∈ V i, ∀ a : α, 0 ≤ v_i a) :
    IsExPostIROn f (clarkePayment f) V := by
  classical
  rw [isExPostIROn_iff_forall_profile]
  intro v hv i
  rw [quasilinearUtility_apply, clarkePayment_apply]
  have hsum : v i (f v) + ∑ j ∈ Finset.univ.erase i, v j (f v) = ∑ j : ι, v j (f v) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ v j (f v)) (Finset.mem_univ i)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, v j a) ≤
        ∑ j : ι, v j (f v) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hvi : 0 ≤ v i a := hnonneg i (v i) (hv i) a
    have hsplit : v i a + ∑ j ∈ Finset.univ.erase i, v j a = ∑ j : ι, v j a :=
      Finset.add_sum_erase Finset.univ (fun j ↦ v j a) (Finset.mem_univ i)
    have hwelf : ∑ j : ι, v j a ≤ ∑ j : ι, v j (f v) := hf v hv a
    linarith
  linarith

/-! ### Canonical welfare maximizer and hypothesis-sharpness witnesses -/

/-- Canonical utilitarian welfare-maximizing allocation rule on a finite nonempty outcome space
$\alpha$, selecting an outcome attaining $\max_{a \in \alpha} \sum_{i \in \iota} b_i(a)$. -/
noncomputable def welfareMaximizer (b : ι → α → ℝ) : α :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ ∑ i : ι, b i a)).choose

/-- `welfareMaximizer` maximizes utilitarian social welfare across all valuation profiles. -/
theorem maximizesWelfare_welfareMaximizer :
    MaximizesWelfare (ι := ι) (α := α) welfareMaximizer := by
  intro b a
  have hspec :=
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' ↦ ∑ i : ι, b i a')).choose_spec.2
  change ∑ i : ι, b i a ≤ ∑ i : ι, b i (welfareMaximizer b)
  unfold welfareMaximizer
  rw [← hspec]
  exact Finset.le_sup' (fun a' ↦ ∑ i : ι, b i a') (Finset.mem_univ a)

/-- Sharpness of nonnegative valuations for Clarke individual rationality: whenever $\iota$ is
nonempty, `(f, clarkePayment f)` fails unrestricted `IsExPostIR` on signed valuations. -/
theorem not_isExPostIR_clarkePayment [Nonempty ι] (f : (ι → α → ℝ) → α) :
    ¬ IsExPostIR f (clarkePayment f) := by
  classical
  intro hir
  rw [isExPostIR_iff_forall_profile] at hir
  obtain ⟨i⟩ := ‹Nonempty ι›
  let v : ι → α → ℝ := Function.update 0 i (fun _ ↦ -1)
  have hle := hir v i
  rw [quasilinearUtility_apply, clarkePayment_apply] at hle
  have herase : ∀ a, ∑ j ∈ Finset.univ.erase i, v j a = 0 := fun a ↦
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [v, Function.update_of_ne (Finset.mem_erase.mp hj).1, Pi.zero_apply]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, v j a) = 0 := by
    simp only [herase, Finset.sup'_const]
  have hvi : v i (f v) = -1 := by simp only [v, Function.update_self]
  rw [hsup, herase (f v), hvi] at hle
  norm_num at hle

end ClarkePivot

section ZeroPaymentSharpness

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Sharpness of Groves transfers: when $|\iota| \ge 2$ and $|\alpha| \ge 2$, pairing any
welfare-maximizing allocation rule on nonnegative valuations with identically zero payments fails
DSIC on nonnegative valuations. -/
theorem not_isDSICOn_zero_of_maximizesWelfareOn (hι : 1 < Fintype.card ι)
    (hα : 1 < Fintype.card α) {f : (ι → α → ℝ) → α}
    (hf : MaximizesWelfareOn f (fun _ ↦ {v : α → ℝ | ∀ a, 0 ≤ v a})) :
    ¬ IsDSICOn f 0 (fun _ ↦ {v : α → ℝ | ∀ a, 0 ≤ v a}) := by
  classical
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card hι
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card hα
  intro hdsic
  rw [isDSICOn_iff] at hdsic
  let v_i : α → ℝ := fun a ↦ if a = a₁ then 1 else 0
  let b : ι → α → ℝ := fun j a ↦ if j = k ∧ a = a₀ then 2 else 0
  let b'_i : α → ℝ := fun a ↦ if a = a₁ then 3 else 0
  have hv_i : ∀ a, 0 ≤ v_i a := fun a ↦ by dsimp only [v_i]; split_ifs <;> norm_num
  have hb : ∀ j a, 0 ≤ b j a := fun j a ↦ by dsimp only [b]; split_ifs <;> norm_num
  have hb'_i : ∀ a, 0 ≤ b'_i a := fun a ↦ by dsimp only [b'_i]; split_ifs <;> norm_num
  have hineq := hdsic i v_i hv_i b hb b'_i hb'_i
  let bTrue := Function.update b i v_i
  let bDev := Function.update b i b'_i
  have hbTrue_mem : ∀ j, bTrue j ∈ {v : α → ℝ | ∀ a, 0 ≤ v a} := fun j a ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bTrue, Function.update_self] using hv_i a
    · simpa only [bTrue, Function.update_of_ne hne] using hb j a
  have hbDev_mem : ∀ j, bDev j ∈ {v : α → ℝ | ∀ a, 0 ≤ v a} := fun j a ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bDev, Function.update_self] using hb'_i a
    · simpa only [bDev, Function.update_of_ne hne] using hb j a
  have hsum_erase : ∀ a, ∑ j ∈ Finset.univ.erase i, b j a = if a = a₀ then 2 else 0 := fun a ↦ by
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase k, b j a = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [b, (Finset.mem_erase.mp hj).1, false_and, ↓reduceIte]
    rw [hrest, add_zero]; simp only [b, true_and]
  have hwTrue_eval : ∀ a, ∑ j : ι, bTrue j a = v_i a + (if a = a₀ then 2 else 0) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [bTrue, Function.update_self]
    · rw [← hsum_erase a]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [bTrue, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hwDev_eval : ∀ a, ∑ j : ι, bDev j a = b'_i a + (if a = a₀ then 2 else 0) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [bDev, Function.update_self]
    · rw [← hsum_erase a]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [bDev, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hfTrue_ne : f bTrue ≠ a₁ := by
    intro h_eq
    have hle := hf bTrue hbTrue_mem a₀
    rw [h_eq, hwTrue_eval a₀, hwTrue_eval a₁] at hle
    simp only [v_i, ha, ha.symm, ↓reduceIte] at hle; norm_num at hle
  have hfDev_eq : f bDev = a₁ := by
    by_contra h_ne
    have hle := hf bDev hbDev_mem a₁
    rw [hwDev_eval a₁, hwDev_eval (f bDev)] at hle
    by_cases h0 : f bDev = a₀
    · simp only [b'_i, h0, ha, ha.symm, ↓reduceIte] at hle; norm_num at hle
    · simp only [b'_i, h_ne, h0, ha.symm, ↓reduceIte] at hle; norm_num at hle
  simp only [quasilinearUtility_apply, Pi.zero_apply, sub_zero] at hineq
  change v_i (f bDev) ≤ v_i (f bTrue) at hineq
  rw [hfDev_eq] at hineq
  simp only [v_i, hfTrue_ne, ↓reduceIte] at hineq
  norm_num at hineq

/-- Sharpness of Groves transfers on $(\mathbb{R}^\alpha)^\iota$: when $|\iota| \ge 2$ and
$|\alpha| \ge 2$, pairing any welfare-maximizing allocation rule with zero payments fails
unrestricted DSIC. -/
theorem not_isDSIC_zero_of_maximizesWelfare (hι : 1 < Fintype.card ι) (hα : 1 < Fintype.card α)
    {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) : ¬ IsDSIC f 0 :=
  fun h ↦ not_isDSICOn_zero_of_maximizesWelfareOn hι hα (hf.maximizesWelfareOn _) (h.isDSICOn _)

end ZeroPaymentSharpness
end QuasilinearCore

namespace MatchingCore
/-!
# Two-Sided Stable Matchings, Gale–Shapley Deferred Acceptance, and Rural Hospitals

This module develops classical two-sided one-to-one stable matching theory directly on canonical
`Mathlib` partial bijections `U ≃. A` (`PEquiv U A`) and family-of-linear-orders rankings
`(Fu : U → LinearOrder A)` and `(Fa : A → LinearOrder U)` (`a < b` meaning `b` is strictly
preferred over `a`):

1. **Blocking pairs and stability**: `GameTheory.userStrictlyPrefers`,
   `GameTheory.armStrictlyPrefers`, `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`,
   and `GameTheory.stableMatchings`, together with `PEquiv.symm` duality exchanging `(Fu, Fa)` with
   `(Fa, Fu)`.
2. **Gale–Shapley deferred acceptance**: `GameTheory.userOptimalMatching` and
   `GameTheory.armOptimalMatching`, proving existence of stable matchings on finite markets
   (`GameTheory.isStableMatching_userOptimalMatching`, `GameTheory.nonempty_stableMatchings`),
   user-optimality and arm-pessimality of `userOptimalMatching`, and user-pessimality and
   arm-optimality of `armOptimalMatching`.
3. **Rural Hospitals / Lone Wolf invariance**: `GameTheory.isSome_eq_of_isStableMatching` and
   `GameTheory.symm_isSome_eq_of_isStableMatching` prove that the set of matched users and matched
   arms is invariant across all stable matchings; `GameTheory.isSome_of_isStableMatching_of_card_le`
   proves that every user is matched whenever `Fintype.card U ≤ Fintype.card A`.
4. **Multiplicity benchmark**: `GameTheory.exists_fin_two_userOptimal_ne_armOptimal` exhibits a
   strict ranking on `Fin 2` where `userOptimalMatching` and `armOptimalMatching` are distinct.

## Main declarations

- `GameTheory.userStrictlyPrefers`, `GameTheory.armStrictlyPrefers`,
  `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`, `GameTheory.stableMatchings`.
- `GameTheory.userOptimalMatching`, `GameTheory.armOptimalMatching`,
  `GameTheory.isStableMatching_userOptimalMatching`,
  `GameTheory.isStableMatching_armOptimalMatching`, `GameTheory.nonempty_stableMatchings`.
- `GameTheory.userOptimalMatching_optimal`, `GameTheory.userOptimalMatching_armPessimal`,
  `GameTheory.armOptimalMatching_userPessimal`, `GameTheory.armOptimalMatching_optimal`.
- `GameTheory.isSome_eq_of_isStableMatching`, `GameTheory.symm_isSome_eq_of_isStableMatching`,
  `GameTheory.isSome_of_isStableMatching_of_card_le`,
  `GameTheory.exists_fin_two_userOptimal_ne_armOptimal`.
-/




section Definitions

variable {U A : Type*}

private theorem pequiv_symm_eq_some_iff {M : U ≃. A} {i : U} {j : A} :
    M.symm j = some i ↔ M i = some j := by
  simpa [Option.mem_def] using (M.mem_iff_mem (a := i) (b := j))

/-- User `i` strictly prefers arm `j` over her current partner `M i` under strict user rankings
`Fu : U → LinearOrder A` (with any arm preferred over being unmatched `none`). -/
def userStrictlyPrefers (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) : Prop :=
  match M i with
  | none => True
  | some j₀ => @LT.lt A (Fu i).toLT j₀ j

theorem userStrictlyPrefers_def (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) :
    userStrictlyPrefers Fu M i j =
      match M i with
      | none => True
      | some j₀ => @LT.lt A (Fu i).toLT j₀ j := by rfl

@[simp]
theorem userStrictlyPrefers_iff {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    userStrictlyPrefers Fu M i j ↔
      ∀ j₀ : A, M i = some j₀ → @LT.lt A (Fu i).toLT j₀ j := by
  cases h : M i <;> simp [userStrictlyPrefers, h]

/-- Arm `j` strictly prefers user `i` over its current partner `M.symm j` under strict arm rankings
`Fa : A → LinearOrder U` (with any user preferred over being unmatched `none`). -/
def armStrictlyPrefers (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) : Prop :=
  match M.symm j with
  | none => True
  | some i₀ => @LT.lt U (Fa j).toLT i₀ i

theorem armStrictlyPrefers_def (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) :
    armStrictlyPrefers Fa M j i =
      match M.symm j with
      | none => True
      | some i₀ => @LT.lt U (Fa j).toLT i₀ i := by rfl

@[simp]
theorem armStrictlyPrefers_iff {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    armStrictlyPrefers Fa M j i ↔
      ∀ i₀ : U, M.symm j = some i₀ → @LT.lt U (Fa j).toLT i₀ i := by
  cases h : M.symm j <;> simp [armStrictlyPrefers, h]

theorem userStrictlyPrefers_symm {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    userStrictlyPrefers Fa M.symm j i ↔ armStrictlyPrefers Fa M j i := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rfl

theorem armStrictlyPrefers_symm {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    armStrictlyPrefers Fu M.symm i j ↔ userStrictlyPrefers Fu M i j := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rw [PEquiv.symm_symm]

/-- Pair `(i, j)` blocks matching `M` under `(Fu, Fa)` if `i` strictly prefers `j` to `M i` and `j`
strictly prefers `i` to `M.symm j`. -/
def IsBlockingPair (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) : Prop :=
  userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i

theorem isBlockingPair_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) :
    IsBlockingPair Fu Fa M i j =
      (userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i) := by rfl

@[simp, grind =]
theorem isBlockingPair_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} :
    IsBlockingPair Fu Fa M i j ↔
      userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i := by rfl

theorem IsBlockingPair.ne_some {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} (h : IsBlockingPair Fu Fa M i j) : M i ≠ some j := by
  intro hM
  let _ := Fu i
  exact lt_irrefl j (userStrictlyPrefers_iff.mp h.1 j hM)

theorem isBlockingPair_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {j : A} {i : U} :
    IsBlockingPair Fa Fu M.symm j i ↔ IsBlockingPair Fu Fa M i j := by
  rw [isBlockingPair_iff, isBlockingPair_iff, userStrictlyPrefers_symm, armStrictlyPrefers_symm,
    and_comm]

/-- A matching `M : U ≃. A` is stable under `(Fu, Fa)` if it admits no blocking pair. -/
def IsStableMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) : Prop :=
  ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j

theorem isStableMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) :
    IsStableMatching Fu Fa M = ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

@[simp, grind =]
theorem isStableMatching_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fu Fa M ↔ ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

/-- The set of all stable matchings under strict rankings `(Fu, Fa)`. -/
def stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) : Set (U ≃. A) :=
  {M | IsStableMatching Fu Fa M}

theorem stableMatchings_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    stableMatchings Fu Fa = {M | IsStableMatching Fu Fa M} := by rfl

@[simp]
theorem mem_stableMatchings_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    M ∈ stableMatchings Fu Fa ↔ IsStableMatching Fu Fa M := by rfl

theorem isStableMatching_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fa Fu M.symm ↔ IsStableMatching Fu Fa M := by
  simp only [isStableMatching_iff, isBlockingPair_symm]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

end Definitions

section GaleShapleyHelpers

private def gsProposes {U A : Type*} (Fu : U → LinearOrder A) (R : U → Finset A)
    (i : U) (j : A) : Prop :=
  ∃ hne : (R i).Nonempty, @Finset.max' A (Fu i) (R i) hne = j

private theorem gsProposes_mem {U A : Type*} {Fu : U → LinearOrder A}
    {R : U → Finset A} {i : U} {j : A} (h : gsProposes Fu R i j) : j ∈ R i := by
  rcases h with ⟨hne, rfl⟩
  let _ := Fu i
  exact Finset.max'_mem (R i) hne

private noncomputable def gsProposers {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (R : U → Finset A) (j : A) : Finset U := by
  classical
  exact Finset.univ.filter fun i ↦ gsProposes Fu R i j

private theorem mem_gsProposers_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {R : U → Finset A} {j : A} {i : U} : i ∈ gsProposers Fu R j ↔ gsProposes Fu R i j := by
  classical
  simp [gsProposers]

private noncomputable def gsHeld {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (j : A) : Option U := by
  classical
  exact if h : (gsProposers Fu R j).Nonempty then
    some (@Finset.max' U (Fa j) (gsProposers Fu R j) h)
  else none

private theorem gsHeld_eq_some_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {j : A} {i : U} :
    gsHeld Fu Fa R j = some i ↔
      ∃ h : (gsProposers Fu R j).Nonempty,
        @Finset.max' U (Fa j) (gsProposers Fu R j) h = i := by
  classical
  unfold gsHeld
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem gsProposes_of_gsHeld_eq_some {U A : Type*} [Fintype U]
    {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {R : U → Finset A} {j : A} {i : U}
    (h : gsHeld Fu Fa R j = some i) : gsProposes Fu R i j := by
  obtain ⟨hne, rfl⟩ := gsHeld_eq_some_iff.mp h
  let _ := Fa j
  exact mem_gsProposers_iff.mp (Finset.max'_mem (gsProposers Fu R j) hne)

private theorem le_gsHeld_of_gsProposes {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {i : U} {j : A} (hp : gsProposes Fu R i j) :
    ∃ i' : U, gsHeld Fu Fa R j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hmem : i ∈ gsProposers Fu R j := mem_gsProposers_iff.mpr hp
  have hne : (gsProposers Fu R j).Nonempty := ⟨i, hmem⟩
  let l := Fa j
  refine ⟨@Finset.max' U l (gsProposers Fu R j) hne, gsHeld_eq_some_iff.mpr ⟨hne, rfl⟩, ?_⟩
  exact @Finset.le_max' U l (gsProposers Fu R j) i hmem

private noncomputable def gsStep {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (i : U) : Finset A := by
  classical
  exact (R i).filter fun j ↦ gsProposes Fu R i j → gsHeld Fu Fa R j = some i

private theorem mem_gsStep_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {i : U} {j : A} :
    j ∈ gsStep Fu Fa R i ↔ j ∈ R i ∧ (gsProposes Fu R i j → gsHeld Fu Fa R j = some i) := by
  classical
  simp [gsStep]

private theorem gsStep_subset {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (i : U) : gsStep Fu Fa R i ⊆ R i :=
  fun _ hj ↦ (mem_gsStep_iff.mp hj).1

end GaleShapleyHelpers

section GaleShapley

variable {U A : Type*} [Fintype U] [Fintype A]

private noncomputable def gsIter (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ) :
    U → Finset A :=
  (gsStep Fu Fa)^[n] fun _ ↦ Finset.univ

private theorem gsIter_succ (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ) :
    gsIter Fu Fa (n + 1) = gsStep Fu Fa (gsIter Fu Fa n) :=
  Function.iterate_succ_apply' (gsStep Fu Fa) n _

private theorem gsIter_antitone (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    Antitone (gsIter Fu Fa) := by
  refine antitone_nat_of_succ_le fun n i ↦ ?_
  rw [gsIter_succ]
  exact gsStep_subset Fu Fa (gsIter Fu Fa n) i

private theorem gsHeld_mono_succ (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ)
    {j : A} {i : U} (h : gsHeld Fu Fa (gsIter Fu Fa n) j = some i) :
    ∃ i' : U, gsHeld Fu Fa (gsIter Fu Fa (n + 1)) j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hp : gsProposes Fu (gsIter Fu Fa n) i j := gsProposes_of_gsHeld_eq_some h
  have hj_next : j ∈ gsIter Fu Fa (n + 1) i := by
    rw [gsIter_succ, mem_gsStep_iff]
    exact ⟨gsProposes_mem hp, fun _ ↦ h⟩
  have hp_next : gsProposes Fu (gsIter Fu Fa (n + 1)) i j := by
    refine ⟨⟨j, hj_next⟩, ?_⟩
    let l := Fu i
    rcases hp with ⟨hne, hmax⟩
    refine le_antisymm ?_ (@Finset.le_max' A l (gsIter Fu Fa (n + 1) i) j hj_next)
    have hmem_old : @Finset.max' A l (gsIter Fu Fa (n + 1) i) ⟨j, hj_next⟩ ∈ gsIter Fu Fa n i :=
      gsIter_antitone Fu Fa (Nat.le_succ n) i
        (@Finset.max'_mem A l (gsIter Fu Fa (n + 1) i) ⟨j, hj_next⟩)
    simpa [hmax] using @Finset.le_max' A l (gsIter Fu Fa n i) _ hmem_old
  exact le_gsHeld_of_gsProposes hp_next

private theorem gsHeld_mono_le (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) {m n : ℕ}
    (hmn : m ≤ n) {j : A} {i : U} (h : gsHeld Fu Fa (gsIter Fu Fa m) j = some i) :
    ∃ i' : U, gsHeld Fu Fa (gsIter Fu Fa n) j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  induction n, hmn using Nat.le_induction with
  | base =>
    let _ := Fa j
    exact ⟨i, h, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨i₁, hi₁, hle₁⟩ := ih
    obtain ⟨i₂, hi₂, hle₂⟩ := gsHeld_mono_succ Fu Fa k hi₁
    let _ := Fa j
    exact ⟨i₂, hi₂, le_trans hle₁ hle₂⟩

private theorem gsStep_fixed_at_bound (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    gsStep Fu Fa (gsIter Fu Fa (Fintype.card U * Fintype.card A)) =
      gsIter Fu Fa (Fintype.card U * Fintype.card A) := by
  classical
  let totalCard : (U → Finset A) → ℕ := fun R ↦ ∑ i : U, (R i).card
  have h0 : totalCard (gsIter Fu Fa 0) = Fintype.card U * Fintype.card A := by
    simp [totalCard, gsIter]
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card U * Fintype.card A,
      totalCard (gsIter Fu Fa (k + 1)) < totalCard (gsIter Fu Fa k) := by
    intro k hk
    have hk_ne : gsStep Fu Fa (gsIter Fu Fa k) ≠ gsIter Fu Fa k := by
      intro heq
      apply hne
      have hconst : ∀ d : ℕ, gsIter Fu Fa (k + d) = gsIter Fu Fa k := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih => rw [← Nat.add_assoc, gsIter_succ, ih, heq]
      have hN := hconst (Fintype.card U * Fintype.card A - k)
      rw [Nat.add_sub_of_le hk] at hN
      rw [hN, heq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, gsIter Fu Fa (k + 1) i₀ ≠ gsIter Fu Fa k i₀ := by
      simpa [funext_iff, gsIter_succ] using hk_ne
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (gsIter_antitone Fu Fa k.le_succ i)) ?_
    exact ⟨i₀, Finset.mem_univ i₀,
      Finset.card_lt_card ((gsIter_antitone Fu Fa k.le_succ i₀).ssubset_of_ne hi₀)⟩
  have hbound : ∀ k ≤ Fintype.card U * Fintype.card A + 1,
      totalCard (gsIter Fu Fa k) + k ≤ Fintype.card U * Fintype.card A := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk' : k ≤ Fintype.card U * Fintype.card A := Nat.le_of_succ_le_succ hk
      have ih' := ih (Nat.le_succ_of_le hk')
      have hlt := hstrict k hk'
      omega
  have := hbound (Fintype.card U * Fintype.card A + 1) le_rfl
  omega

private noncomputable def gsFinal (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U → Finset A :=
  gsIter Fu Fa (Fintype.card U * Fintype.card A)

private theorem gsFinal_fixed (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    gsStep Fu Fa (gsFinal Fu Fa) = gsFinal Fu Fa :=
  gsStep_fixed_at_bound Fu Fa

private theorem gsHeld_gsFinal_of_gsProposes {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {i : U} {j : A} (hp : gsProposes Fu (gsFinal Fu Fa) i j) :
    gsHeld Fu Fa (gsFinal Fu Fa) j = some i := by
  have hj : j ∈ gsStep Fu Fa (gsFinal Fu Fa) i := by
    rw [gsFinal_fixed]
    exact gsProposes_mem hp
  exact (mem_gsStep_iff.mp hj).2 hp

/-- The user-optimal (and arm-pessimal) stable matching produced by user-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A := by
  classical
  exact
    { toFun := fun i ↦
        if h : (gsFinal Fu Fa i).Nonempty then
          some (@Finset.max' A (Fu i) (gsFinal Fu Fa i) h)
        else none
      invFun := fun j ↦ gsHeld Fu Fa (gsFinal Fu Fa) j
      inv := fun i j ↦ by
        constructor
        · intro hj
          obtain ⟨h, hmax⟩ := gsProposes_of_gsHeld_eq_some hj
          split_ifs
          exact congrArg some hmax
        · intro hi
          split_ifs at hi with h
          exact gsHeld_gsFinal_of_gsProposes ⟨h, Option.some.inj hi⟩ }

private theorem userOptimalMatching_apply_eq_some_iff {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {i : U} {j : A} :
    userOptimalMatching Fu Fa i = some j ↔ gsProposes Fu (gsFinal Fu Fa) i j := by
  classical
  unfold userOptimalMatching gsProposes
  dsimp
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The arm-optimal (and user-pessimal) stable matching produced by arm-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A :=
  (userOptimalMatching Fa Fu).symm

theorem armOptimalMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    armOptimalMatching Fu Fa = (userOptimalMatching Fa Fu).symm := by rfl

@[simp]
theorem armOptimalMatching_symm (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (armOptimalMatching Fu Fa).symm = userOptimalMatching Fa Fu := by
  simp [armOptimalMatching]

/-- User-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (userOptimalMatching Fu Fa) := by
  intro i j ⟨hu, ha⟩
  have hj_not_final : j ∉ gsFinal Fu Fa i := by
    intro hj_mem
    have hne : (gsFinal Fu Fa i).Nonempty := ⟨j, hj_mem⟩
    let l := Fu i
    have hm : userOptimalMatching Fu Fa i = some (@Finset.max' A l (gsFinal Fu Fa i) hne) :=
      userOptimalMatching_apply_eq_some_iff.mpr ⟨hne, rfl⟩
    have hlt : @LT.lt A l.toLT (@Finset.max' A l (gsFinal Fu Fa i) hne) j :=
      userStrictlyPrefers_iff.mp hu _ hm
    exact not_lt_of_ge (@Finset.le_max' A l (gsFinal Fu Fa i) j hj_mem) hlt
  have hex : ∃ k < Fintype.card U * Fintype.card A,
      j ∈ gsIter Fu Fa k i ∧ j ∉ gsIter Fu Fa (k + 1) i := by
    by_contra! hall
    have hmem : ∀ k ≤ Fintype.card U * Fintype.card A, j ∈ gsIter Fu Fa k i := by
      intro k hk
      induction k with
      | zero => simp [gsIter]
      | succ k ih => exact hall k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
    exact hj_not_final (hmem _ le_rfl)
  obtain ⟨k, hk_lt, hj_k, hj_k1⟩ := hex
  rw [gsIter_succ, mem_gsStep_iff, not_and] at hj_k1
  have hnot_imp := hj_k1 hj_k
  push Not at hnot_imp
  rcases hnot_imp with ⟨hp_k, hheld_ne⟩
  obtain ⟨i₁, hi₁, hle₁⟩ := le_gsHeld_of_gsProposes hp_k
  let la := Fa j
  have hlt₁ : @LT.lt U la.toLT i i₁ := lt_of_le_of_ne hle₁ fun heq ↦ hheld_ne (heq ▸ hi₁)
  obtain ⟨i₂, hi₂, hle₂⟩ := gsHeld_mono_le Fu Fa (Nat.le_of_lt hk_lt) hi₁
  have hsymm : (userOptimalMatching Fu Fa).symm j = some i₂ := hi₂
  have hlt₂ : @LT.lt U la.toLT i₂ i := armStrictlyPrefers_iff.mp ha i₂ hsymm
  exact lt_asymm hlt₁ (lt_of_le_of_lt hle₂ hlt₂)

/-- Arm-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  rw [← isStableMatching_symm, armOptimalMatching_symm]
  exact isStableMatching_userOptimalMatching Fa Fu

private theorem mem_gsIter_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) (n : ℕ) {i : U} {j : A} (hij : M i = some j) :
    j ∈ gsIter Fu Fa n i := by
  induction n generalizing i j with
  | zero => simp [gsIter]
  | succ n ih =>
    rw [gsIter_succ, mem_gsStep_iff]
    refine ⟨ih hij, fun hp ↦ ?_⟩
    by_contra hne
    obtain ⟨i', hi', hle⟩ := le_gsHeld_of_gsProposes hp
    let la := Fa j
    have hlt_arm : @LT.lt U la.toLT i i' := lt_of_le_of_ne hle fun heq ↦ hne (heq ▸ hi')
    have hp' : gsProposes Fu (gsIter Fu Fa n) i' j := gsProposes_of_gsHeld_eq_some hi'
    have hsymm_j : M.symm j = some i := pequiv_symm_eq_some_iff.mpr hij
    have ha_pref : armStrictlyPrefers Fa M j i' := by
      rw [armStrictlyPrefers_iff]
      intro i₀ hi₀
      rw [hsymm_j, Option.some.injEq] at hi₀
      subst hi₀
      exact hlt_arm
    have hu_pref : userStrictlyPrefers Fu M i' j := by
      rw [userStrictlyPrefers_iff]
      intro j' hj'
      have hj'_mem : j' ∈ gsIter Fu Fa n i' := ih hj'
      let lu := Fu i'
      rcases hp' with ⟨hne', hmax'⟩
      have hle' : @LE.le A lu.toLE j' j := by
        simpa [hmax'] using @Finset.le_max' A lu (gsIter Fu Fa n i') j' hj'_mem
      refine lt_of_le_of_ne hle' fun heq ↦ ?_
      subst heq
      have hs' : M.symm j' = some i' := pequiv_symm_eq_some_iff.mpr hj'
      have hi'_eq : i' = i := Option.some.inj (hs'.symm.trans hsymm_j)
      exact (ne_of_lt hlt_arm) hi'_eq.symm
    exact hM i' j ⟨hu_pref, ha_pref⟩

/-- **User-optimality of user-proposing Gale–Shapley**: for every stable matching `M` and every
user `i` matched to `j` in `M`, `userOptimalMatching Fu Fa` matches `i` to an arm at least as
preferred as `j`. -/
theorem userOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {i : U} {j : A} (hij : M i = some j) :
    ∃ j' : A, userOptimalMatching Fu Fa i = some j' ∧ @LE.le A (Fu i).toLE j j' := by
  have hj_mem : j ∈ gsFinal Fu Fa i := mem_gsIter_of_isStableMatching hM _ hij
  have hne : (gsFinal Fu Fa i).Nonempty := ⟨j, hj_mem⟩
  let lu := Fu i
  exact ⟨@Finset.max' A lu (gsFinal Fu Fa i) hne,
    userOptimalMatching_apply_eq_some_iff.mpr ⟨hne, rfl⟩,
    @Finset.le_max' A lu (gsFinal Fu Fa i) j hj_mem⟩

private theorem ruralHospitals_compare_userOptimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) :
    (∀ i : U, (M i).isSome = (userOptimalMatching Fu Fa i).isSome) ∧
      (∀ j : A, (M.symm j).isSome = ((userOptimalMatching Fu Fa).symm j).isSome) ∧
      (∀ (j : A) (i₀ i : U), (userOptimalMatching Fu Fa).symm j = some i₀ → M.symm j = some i →
        @LE.le U (Fa j).toLE i₀ i) := by
  classical
  let M₀ := userOptimalMatching Fu Fa
  let S : Finset U := Finset.univ.filter fun i ↦ M₀ i ≠ M i
  have hS_some : ∀ i ∈ S, ∃ j₁ : A, M₀ i = some j₁ ∧ userStrictlyPrefers Fu M i j₁ := by
    intro i hi
    have hne : M₀ i ≠ M i := (Finset.mem_filter.mp hi).2
    cases h₀ : M₀ i with
    | none =>
      cases hm : M i with
      | none => exact absurd (h₀.trans hm.symm) hne
      | some j =>
        obtain ⟨j', hj', -⟩ := userOptimalMatching_optimal hM hm
        change M₀ i = some j' at hj'
        rw [h₀] at hj'
        cases hj'
    | some j₁ =>
      refine ⟨j₁, rfl, userStrictlyPrefers_iff.mpr fun j₂ hm ↦ ?_⟩
      obtain ⟨j', hj', hle⟩ := userOptimalMatching_optimal hM hm
      change M₀ i = some j' at hj'
      rw [h₀, Option.some.injEq] at hj'
      subst hj'
      let _ := Fu i
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      subst heq
      exact hne (h₀.trans hm.symm)
  have hS_step : ∀ i ∈ S, ∀ j₁ : A, M₀ i = some j₁ →
      ∃ u ∈ S, M.symm j₁ = some u ∧ @LT.lt U (Fa j₁).toLT i u := by
    intro i hi j₁ hj₁
    obtain ⟨j₁', hj₁', hu_pref⟩ := hS_some i hi
    rw [hj₁, Option.some.injEq] at hj₁'
    subst hj₁'
    have hnot_arm : ¬ armStrictlyPrefers Fa M j₁ i := fun ha ↦ hM i j₁ ⟨hu_pref, ha⟩
    rw [armStrictlyPrefers_iff] at hnot_arm
    push Not at hnot_arm
    obtain ⟨u, hu_symm, hle_iu⟩ := hnot_arm
    let la := Fa j₁
    have hu_ne : u ≠ i := by
      intro heq_u
      subst heq_u
      have hMu : M u = some j₁ := pequiv_symm_eq_some_iff.mp hu_symm
      exact (Finset.mem_filter.mp hi).2 (hj₁.trans hMu.symm)
    have hlt : @LT.lt U la.toLT i u := lt_of_le_of_ne hle_iu hu_ne.symm
    have hu_S : u ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun heq ↦ hu_ne ?_⟩
      have hM₀u : M₀ u = some j₁ := heq.trans (pequiv_symm_eq_some_iff.mp hu_symm)
      have hs1 := pequiv_symm_eq_some_iff.mpr hM₀u
      have hs2 := pequiv_symm_eq_some_iff.mpr hj₁
      exact Option.some.inj (hs1.symm.trans hs2)
    exact ⟨u, hu_S, hu_symm, hlt⟩
  let f : S → A := fun i ↦ (hS_some i.1 i.2).choose
  have hf_spec : ∀ i : S, M₀ i.1 = some (f i) := fun i ↦ (hS_some i.1 i.2).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    ext
    have h1 := hf_spec i₁
    have h2 : M₀ i₂.1 = some (f i₁) := heq ▸ hf_spec i₂
    have hs1 := pequiv_symm_eq_some_iff.mpr h1
    have hs2 := pequiv_symm_eq_some_iff.mpr h2
    exact Option.some.inj (hs1.symm.trans hs2)
  let g : S → S := fun i ↦
    ⟨(hS_step i.1 i.2 (f i) (hf_spec i)).choose,
      (hS_step i.1 i.2 (f i) (hf_spec i)).choose_spec.1⟩
  have hg_spec : ∀ i : S, M.symm (f i) = some (g i).1 :=
    fun i ↦ (hS_step i.1 i.2 (f i) (hf_spec i)).choose_spec.2.1
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    apply hf_inj
    have h1 : M (g i₁).1 = some (f i₁) := pequiv_symm_eq_some_iff.mp (hg_spec i₁)
    have h2 : M (g i₂).1 = some (f i₂) := pequiv_symm_eq_some_iff.mp (hg_spec i₂)
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · obtain ⟨j₁, hj₁, -⟩ := hS_some i hi
      obtain ⟨i₀, hi₀⟩ := hg_surj ⟨i, hi⟩
      have hMi : M i = some (f i₀) := by
        have := pequiv_symm_eq_some_iff.mp (hg_spec i₀)
        simpa [hi₀] using this
      simp [M₀, hj₁, hMi]
    · have heq : M₀ i = M i := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [M₀, heq]
  · intro j
    cases h₀ : M₀.symm j with
    | none =>
      cases hm : M.symm j with
      | none => rfl
      | some u =>
        have hMu : M u = some j := pequiv_symm_eq_some_iff.mp hm
        have hu_S : u ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, fun heq ↦ ?_⟩
          have hM₀u : M₀.symm j = some u := pequiv_symm_eq_some_iff.mpr (heq.trans hMu)
          rw [h₀] at hM₀u
          cases hM₀u
        obtain ⟨i₀, hi₀⟩ := hg_surj ⟨u, hu_S⟩
        have hMu' : M u = some (f i₀) := by
          have := pequiv_symm_eq_some_iff.mp (hg_spec i₀)
          simpa [hi₀] using this
        have hfj : f i₀ = j := Option.some.inj (hMu'.symm.trans hMu)
        have hM₀j : M₀.symm j = some i₀.1 :=
          pequiv_symm_eq_some_iff.mpr (hfj ▸ hf_spec i₀)
        rw [h₀] at hM₀j
        cases hM₀j
    | some i =>
      have hM₀i : M₀ i = some j := pequiv_symm_eq_some_iff.mp h₀
      by_cases hi : i ∈ S
      · obtain ⟨u, _, hu_symm, -⟩ := hS_step i hi j hM₀i
        simp [hu_symm]
      · have heq : M₀ i = M i := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hMj : M.symm j = some i := pequiv_symm_eq_some_iff.mpr (heq.symm.trans hM₀i)
        simp [hMj]
  · intro j i₀ i h₀ hm
    have hM₀i₀ : M₀ i₀ = some j := pequiv_symm_eq_some_iff.mp h₀
    let la := Fa j
    by_cases hi₀ : i₀ ∈ S
    · obtain ⟨u, _, hu_symm, hlt⟩ := hS_step i₀ hi₀ j hM₀i₀
      rw [hm, Option.some.injEq] at hu_symm
      subst hu_symm
      exact le_of_lt hlt
    · have heq : M₀ i₀ = M i₀ := by
        by_contra hne
        exact hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩)
      have hMj : M.symm j = some i₀ := pequiv_symm_eq_some_iff.mpr (heq.symm.trans hM₀i₀)
      rw [hm, Option.some.injEq] at hMj
      subst hMj
      exact le_rfl

/-- **Arm-pessimality of user-proposing Gale–Shapley**: every stable matching `M` matches each
matched arm `j` to a user at least as preferred by `j` as `(userOptimalMatching Fu Fa).symm j`. -/
theorem userOptimalMatching_armPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {j : A} {i₀ : U}
    (hj : (userOptimalMatching Fu Fa).symm j = some i₀) :
    ∃ i : U, M.symm j = some i ∧ @LE.le U (Fa j).toLE i₀ i := by
  have hcomp := ruralHospitals_compare_userOptimal hM
  have his : (M.symm j).isSome := by
    rw [hcomp.2.1 j, hj]
    rfl
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
  exact ⟨i, hi, hcomp.2.2 j i₀ i hj hi⟩

/-- **User-pessimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
matched user `i`, `armOptimalMatching Fu Fa` matches `i` to an arm no more preferred by `i` than
`M i`. -/
theorem armOptimalMatching_userPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {i : U} {j₀ : A}
    (hi : armOptimalMatching Fu Fa i = some j₀) :
    ∃ j : A, M i = some j ∧ @LE.le A (Fu i).toLE j₀ j := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  have hi' : (userOptimalMatching Fa Fu).symm i = some j₀ := hi
  obtain ⟨j, hj, hle⟩ := userOptimalMatching_armPessimal hM' hi'
  exact ⟨j, by simpa using hj, hle⟩

/-- **Arm-optimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
arm `j` matched to `i` in `M`, `(armOptimalMatching Fu Fa).symm` matches `j` to a user at least as
preferred by `j` as `i`. -/
theorem armOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {j : A} {i : U} (hji : M.symm j = some i) :
    ∃ i' : U, (armOptimalMatching Fu Fa).symm j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  obtain ⟨i', hi', hle⟩ := userOptimalMatching_optimal hM' hji
  exact ⟨i', by simpa using hi', hle⟩

/-- When `Fintype.card U ≤ Fintype.card A`, every user `i : U` is matched in every stable matching
under `(Fu, Fa)`. -/
theorem isSome_of_isStableMatching_of_card_le {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) (hcard : Fintype.card U ≤ Fintype.card A)
    (i : U) : (M i).isSome := by
  classical
  by_contra hnone
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
  let U_m : Finset U := Finset.univ.filter fun u ↦ (M u).isSome
  have hU_lt : U_m.card < Fintype.card U :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hall ↦ by
      have : i ∈ U_m := hall ▸ Finset.mem_univ i
      simp [U_m, hnone] at this)
  have his : ∀ u : U_m, (M u.1).isSome := fun u ↦ (Finset.mem_filter.mp u.2).2
  let φ : U_m → A := fun u ↦ (M u.1).get (his u)
  have hφ_spec : ∀ u : U_m, M u.1 = some (φ u) := fun u ↦ (Option.some_get (his u)).symm
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    ext
    have h1 := hφ_spec u₁
    have h2 : M u₂.1 = some (φ u₁) := heq ▸ hφ_spec u₂
    have hs1 := pequiv_symm_eq_some_iff.mpr h1
    have hs2 := pequiv_symm_eq_some_iff.mpr h2
    exact Option.some.inj (hs1.symm.trans hs2)
  have himg_lt : (U_m.attach.image φ).card < Fintype.card A := by
    calc
      (U_m.attach.image φ).card = U_m.attach.card := Finset.card_image_of_injective _ hφ_inj
      _ = U_m.card := Finset.card_attach
      _ < Fintype.card U := hU_lt
      _ ≤ Fintype.card A := hcard
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := U_m.attach.image φ) (t := Finset.univ) (by simpa using himg_lt)
  have hj_none : M.symm j = none := by
    cases hs : M.symm j with
    | none => rfl
    | some u =>
      exfalso
      have hMu : M u = some j := pequiv_symm_eq_some_iff.mp hs
      have hu_mem : u ∈ U_m := by simp [U_m, hMu]
      apply hj_not
      refine Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, ?_⟩
      exact Option.some.inj ((hφ_spec ⟨u, hu_mem⟩).symm.trans hMu)
  exact hM i j ⟨by simp [userStrictlyPrefers, hnone], by simp [armStrictlyPrefers, hj_none]⟩

end GaleShapley

section FiniteInvariance

variable {U A : Type*} [Finite U] [Finite A]

/-- Every finite two-sided market with strict rankings admits at least one stable matching. -/
theorem nonempty_stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (stableMatchings Fu Fa).Nonempty := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ⟨userOptimalMatching Fu Fa, isStableMatching_userOptimalMatching Fu Fa⟩

/-- **Lone Wolf / Rural Hospitals theorem (users)**: the set of matched users is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (i : U) :
    (M₁ i).isSome = (M₂ i).isSome := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ((ruralHospitals_compare_userOptimal h₁).1 i).trans
    ((ruralHospitals_compare_userOptimal h₂).1 i).symm

/-- **Lone Wolf / Rural Hospitals theorem (arms)**: the set of matched arms is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem symm_isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (j : A) :
    (M₁.symm j).isSome = (M₂.symm j).isSome := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ((ruralHospitals_compare_userOptimal h₁).2.1 j).trans
    ((ruralHospitals_compare_userOptimal h₂).2.1 j).symm

end FiniteInvariance

section Benchmark

/-- On `Fin 2`, there exist strict rankings `(Fu, Fa)` whose user-optimal and arm-optimal stable
matchings are distinct (witnessing non-uniqueness of stable matchings). -/
theorem exists_fin_two_userOptimal_ne_armOptimal :
    ∃ (Fu : Fin 2 → LinearOrder (Fin 2)) (Fa : Fin 2 → LinearOrder (Fin 2)),
      userOptimalMatching Fu Fa ≠ armOptimalMatching Fu Fa ∧
        IsStableMatching Fu Fa (userOptimalMatching Fu Fa) ∧
        IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  let stdOrder : LinearOrder (Fin 2) := inferInstance
  let revOrder : LinearOrder (Fin 2) := LinearOrder.lift' (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _)
  have hrev_lt : ∀ a b : Fin 2, @LT.lt (Fin 2) revOrder.toLT a b ↔
      Equiv.swap (0 : Fin 2) 1 a < Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  have hrev_le : ∀ a b : Fin 2, @LE.le (Fin 2) revOrder.toLE a b ↔
      Equiv.swap (0 : Fin 2) 1 a ≤ Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  let Fu : Fin 2 → LinearOrder (Fin 2) := fun i ↦ if i = 0 then revOrder else stdOrder
  let Fa : Fin 2 → LinearOrder (Fin 2) := fun j ↦ if j = 0 then stdOrder else revOrder
  have hu0 : Fu 0 = revOrder := rfl
  have hu1 : Fu 1 = stdOrder := rfl
  have ha0 : Fa 0 = stdOrder := rfl
  have ha1 : Fa 1 = revOrder := rfl
  refine ⟨Fu, Fa, ?_, isStableMatching_userOptimalMatching Fu Fa,
    isStableMatching_armOptimalMatching Fu Fa⟩
  let M₁ : Fin 2 ≃. Fin 2 := (Equiv.refl (Fin 2)).toPEquiv
  let M₂ : Fin 2 ≃. Fin 2 := (Equiv.swap (0 : Fin 2) 1).toPEquiv
  have hM₁ : IsStableMatching Fu Fa M₁ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 0 (by decide)
      change @LT.lt (Fin 2) (Fu 0).toLT 0 1 at hlt
      rw [hu0, hrev_lt] at hlt
      exact absurd hlt (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 1 (by decide)
      change @LT.lt (Fin 2) (Fu 1).toLT 1 0 at hlt
      rw [hu1] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
  have hM₂ : IsStableMatching Fu Fa M₂ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · have hlt := armStrictlyPrefers_iff.mp ha 1 (by decide)
      change @LT.lt (Fin 2) (Fa 0).toLT 1 0 at hlt
      rw [ha0] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := armStrictlyPrefers_iff.mp ha 0 (by decide)
      change @LT.lt (Fin 2) (Fa 1).toLT 0 1 at hlt
      rw [ha1, hrev_lt] at hlt
      exact absurd hlt (by decide)
  intro heq
  obtain ⟨j₁, hj₁, hle₁⟩ := userOptimalMatching_optimal hM₁ (i := 0) (j := 0) (by decide)
  obtain ⟨j₂, hj₂, hle₂⟩ := armOptimalMatching_userPessimal hM₂ (i := 0) (j₀ := j₁) (heq ▸ hj₁)
  have hj₂_eq : j₂ = 1 := Option.some.inj (hj₂.symm.trans (by decide : M₂ 0 = some 1))
  subst hj₂_eq
  have h01 : @LE.le (Fin 2) (Fu 0).toLE 0 1 :=
    @le_trans _ (Fu 0).toPreorder _ _ _ hle₁ hle₂
  rw [hu0, hrev_le] at h01
  exact absurd h01 (by decide)

end Benchmark
end MatchingCore

/-! ### Interest-Free Project Allocation & Stable Matching Bridge -/

section OwnershipMechanismBridge

/-- **Strategy-proof and individually rational Clarke-pivot allocation for project funding:**
Given finite participants `I`, finite nonempty outcomes `Ω`, and welfare-maximising selection
`welfareMaximizer`, the Clarke-pivot payment mechanism simultaneously:
1. maximises total social welfare;
2. is dominant-strategy incentive compatible (`IsDSIC`);
3. satisfies ex-post individual rationality (`IsExPostIROn`) on all nonnegative valuations `v ≥ 0`. -/
theorem clarke_project_allocation_dsic_and_ir
    {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω] :
    QuasilinearCore.MaximizesWelfare (QuasilinearCore.welfareMaximizer (I := I) (Ω := Ω)) ∧
    QuasilinearCore.IsDSIC (QuasilinearCore.welfareMaximizer (I := I) (Ω := Ω))
      QuasilinearCore.clarkePayment ∧
    QuasilinearCore.IsExPostIROn {v : I → Ω → ℝ | ∀ i ω, 0 ≤ v i ω}
      (QuasilinearCore.welfareMaximizer (I := I) (Ω := Ω))
      QuasilinearCore.clarkePayment := by
  have hmax : QuasilinearCore.MaximizesWelfare (QuasilinearCore.welfareMaximizer (I := I) (Ω := Ω)) :=
    QuasilinearCore.maximizesWelfare_welfareMaximizer
  have hdsic := QuasilinearCore.isDSIC_clarkePayment hmax
  have hir := QuasilinearCore.isExPostIROn_clarkePayment (I := I) (Ω := Ω) hmax
    (V := {v : I → Ω → ℝ | ∀ i ω, 0 ≤ v i ω}) (fun _ hv i ω => hv i ω)
  exact ⟨hmax, hdsic, hir⟩

/-- **Stable matching existence and Rural Hospitals invariance for investors and enterprises:**
For any strict preference profile `(uPref, aPref)` between `m` investors and `n` enterprises:
1. the set of stable matchings is **nonempty**;
2. every two stable matchings match the **exact same** set of investors (and enterprises). -/
theorem investor_enterprise_stable_matching_invariance {m n : ℕ}
    (uPref : Fin m → Equiv.Perm (Fin n)) (aPref : Fin n → Equiv.Perm (Fin m)) :
    (MatchingCore.stableMatchings uPref aPref).Nonempty ∧
    ∀ μ₁ μ₂, MatchingCore.IsStableMatching uPref aPref μ₁ →
      MatchingCore.IsStableMatching uPref aPref μ₂ →
      ∀ u : Fin m, (μ₁ u).isSome = (μ₂ u).isSome :=
  ⟨MatchingCore.nonempty_stableMatchings uPref aPref,
   fun _ _ h1 h2 u => MatchingCore.isSome_eq_of_isStableMatching h1 h2 u⟩

end OwnershipMechanismBridge

end StrategyProofAllocationVCG

#print axioms StrategyProofAllocationVCG.VCGCore.procurement_informationRent_nonneg
#print axioms StrategyProofAllocationVCG.QuasilinearCore.isDSIC_clarkePayment
#print axioms StrategyProofAllocationVCG.QuasilinearCore.isExPostIROn_clarkePayment
#print axioms StrategyProofAllocationVCG.QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare
#print axioms StrategyProofAllocationVCG.MatchingCore.nonempty_stableMatchings
#print axioms StrategyProofAllocationVCG.MatchingCore.isSome_eq_of_isStableMatching
#print axioms StrategyProofAllocationVCG.clarke_project_allocation_dsic_and_ir
#print axioms StrategyProofAllocationVCG.investor_enterprise_stable_matching_invariance
