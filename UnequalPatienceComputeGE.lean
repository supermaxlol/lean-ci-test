/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnerWeights
import GovernedEconomy
import StationaryDividendBoundaries
import PartialDepreciationHouseholdSaving

/-!
# Unequal patience, ownership concentration and governance weights (Stage 1181)

Milestone A1 has a single patience `β`, and milestone A2 recorded that as an exclusion:
in the full-sale ownership dynamics an owner more patient than the share-weighted
average strictly gains share, so no interior stationary division survives unequal
patience there. This stage closes that boundary. Households `i` have heterogeneous
patience `β i`; each carries the share `β i` of its wealth into the next date (Stage
1177's policy, with the Euler growth factor `β i` now type-dependent), so the saving
weights are the discount factors (Stage 1122 `kappa_pinned`), and ownership shares
follow the saving-then-issuance step `stepK γ lam β`: differential saving first, then
issuance of new units at rate `γ`, the fraction `lam` pro rata and the rest as an
equal grant (Stage 882's `issue`).

**Supplied:** the patience distribution `β i`, the issuance rule `(γ, lam)`, initial
shares on the simplex. **Derived:** the whole share path, its concentration limit, the
stationary characterisation, the share-weighted vote along the path, and the aggregate
saving weight.

* `share_dynamics`: the share path stays on the simplex at every date, a type that
  starts with a positive share keeps one, and each step is issuance applied to
  differential saving.
* `patient_concentration` (headline): with every unit sold (`lam = 1`, no equal
  grant), a uniquely most patient type's share is monotone and tends to one, and every
  less patient type's share tends to zero — its ratio to the most patient type's share
  shrinks by the factor `β j / β i < 1` each date. Ownership concentrates completely.
* `stationary_distribution`: with `lam = 1`, interior stationary shares exist exactly
  when patience is equal (Stage 1122 `interior_stationary_iff`). With an equal grant
  (`lam < 1`, `γ > 0`) every one-step image, hence every stationary division, holds
  every type above the positive issuance floor
  `(1 - lam) * γ / card I / (1 + γ)`: the stationary distribution is interior because
  issuance feeds every type, not because saving sustains it. Existence of a stationary
  division under the grant is not proved here; the characterisation is.
* `vote_weights_follow`: governance weights are the shares. With equal patience and
  the rule in force equal to the share-weighted vote, the vote at every date equals
  the rule in force (Stage 1127 `governed_vote_constant`, recovered on the share
  path). `vote_can_flip` (Stage 1127 `saving_flips_vote`): with unequal patience the
  vote can change after one date of differential saving. Equal patience is what
  freezes the vote; it is not claimed that unequal patience must move it.
* `aggregate_saving_heterogeneous`: the aggregate saving weight
  `aggPatience β x = ∑ i, β i * x i` is the share-weighted mean of the type policies,
  trapped between the least and most patient types' weights, and equal to `β i` at the
  vertex distribution concentrated on `i`. With unequal patience it therefore depends
  on the distribution: the aggregate saving law is not distribution-free, in contrast
  to Stage 1131 `distribution_free`, which is the log, common-`β` case. Each type's
  consumption still obeys Stage 1177's Euler equation with its own factor `β i`.
* `no_interior_stationary_unequal` (NEGATIVE): with `lam = 1` and any two types of
  unequal patience, no interior division is stationary; and any type more patient
  than the share-weighted average strictly gains share next date (milestone A2
  `unequal_patience_excluded`, in the form used here). Any claimed stationary split
  with all types positive and patience unequal is false in the full-sale dynamics.
* `cap_binds_eventually` (governance corollary): with `lam = 1` and a uniquely most
  patient type, its share eventually exceeds any cap `κ < 1`, so a vote cap (Stage
  1145) binds eventually unless issuance offsets concentration; with an equal grant
  (`lam < 1`, `γ > 0`) every type's share is instead bounded below by the issuance
  floor at every date after the first, and nobody is driven to zero.

**Built on.** Stage 1122 (`OwnerWeights`: `patient_grows`, `interior_stationary_iff`,
`kappa_pinned`, `owner_economy`), Stage 1127 (`GovernedEconomy`:
`governed_vote_constant`, `saving_flips_vote`, `equal_weights_keep`), milestone A2
(`unequal_patience_excluded`, the open boundary this stage closes), Stage 1177
(`euler_partial`: the type policy whose carry share is `β i`), Stage 882 (`issue`,
`votedRule`, `equal_part_floor`), Stage 909 (`saveStep`, `stepK`, `pathK_simplex`),
Stage 1131 (`distribution_free`, contrasted).

**Status: PARTIAL.** Concentration, the stationary characterisation, the vote
behaviour and the aggregate law are proved for the stated share dynamics, but the
issuance rule `(γ, lam)` is supplied, not chosen inside the economy each date (the
retaken vote under unequal patience remains open, as in Stage 1127); existence of a
stationary division under an equal grant is characterised, not proved; prices, labour
and the compute stock do not feed back into the share step here — that joint clearing
is Stage 1184. Worker saving feeding the same dynamics is Stage 1180.

**Not claimed.** Any number about a real economy, or that concentration is desirable:
the theorems say where the shares go, not where they should.
-/

namespace UnequalPatienceComputeGE

open Finset Filter Topology VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

/-- Ownership shares along the transition: differential saving at the heterogeneous
patience weights `β`, then issuance `(γ, lam)`, each date. -/
noncomputable def sharePath (γ lam : ℝ) (β x0 : I → ℝ) : ℕ → I → ℝ :=
  pathK γ lam (fun _ => β) x0

/-- The aggregate saving weight: the share-weighted mean of the type carry shares. -/
def aggPatience (β x : I → ℝ) : ℝ := ∑ i, β i * x i

/-- **Share dynamics.** The path stays on the simplex, positive shares stay positive,
and each step is issuance applied to differential saving. -/
theorem share_dynamics [Nonempty I] {γ lam : ℝ} {β x0 : I → ℝ}
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hβ : ∀ i, 0 < β i) (hx0 : Simplex x0) :
    (∀ t, Simplex (sharePath γ lam β x0 t)) ∧
      (∀ i, 0 < x0 i → ∀ t, 0 < sharePath γ lam β x0 t i) ∧
      (∀ t i, sharePath γ lam β x0 (t + 1) i =
        issue γ lam (saveStep β (sharePath γ lam β x0 t)) i) := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < x0 i := by
    by_contra h
    push_neg at h
    have hsum : ∑ i, x0 i = 0 :=
      sum_eq_zero fun i _ => le_antisymm (h i) (hx0.1 i)
    rw [hx0.2] at hsum
    norm_num at hsum
  have key : ∀ i, 0 < x0 i → ∀ t, Simplex (pathK γ lam (fun _ => β) x0 t) ∧
      0 < pathK γ lam (fun _ => β) x0 t i :=
    fun i hi => pathK_simplex γ lam (fun _ => β) x0 i hγ hl0 hl1
      (fun _ j => (hβ j).le) (fun _ => hβ i) hx0 hi
  refine ⟨fun t => (key i0 hi0 t).1, fun i hi t => (key i hi t).2, fun t i => ?_⟩
  exact congrFun (pathK_succ γ lam (fun _ => β) x0 t) i

/-- **Ownership concentrates on the most patient.** With every unit sold (`lam = 1`)
and a uniquely most patient type, its share is monotone and tends to one, and every
less patient type's share tends to zero. -/
theorem patient_concentration [Nonempty I] {γ : ℝ} {β x0 : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    Monotone (fun t => sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 0)) ∧
      Tendsto (fun t => sharePath γ 1 β x0 t i) atTop (𝓝 1) := by
  obtain ⟨hsimplex, hpos, hstep⟩ := share_dynamics (γ := γ) (lam := 1) (β := β)
    (x0 := x0) hγ (by norm_num) (le_refl 1) hβ hx0
  have hstep' : ∀ t j, sharePath γ 1 β x0 (t + 1) j =
      β j * sharePath γ 1 β x0 t j / aggPatience β (sharePath γ 1 β x0 t) := by
    intro t j
    rw [hstep t j, VotedOwnership.issue_one γ _ hγ]
    rfl
  have hagg_pos : ∀ t, 0 < aggPatience β (sharePath γ 1 β x0 t) := by
    intro t
    refine lt_of_lt_of_le (mul_pos (hβ i) (hpos i hi0 t)) ?_
    exact single_le_sum (fun j _ => mul_nonneg (hβ j).le ((hsimplex t).1 j))
      (mem_univ i)
  have hagg_le : ∀ t, aggPatience β (sharePath γ 1 β x0 t) ≤ β i := by
    intro t
    calc aggPatience β (sharePath γ 1 β x0 t)
        ≤ ∑ j, β i * sharePath γ 1 β x0 t j := by
          refine sum_le_sum fun j _ => ?_
          by_cases hji : j = i
          · subst hji; exact le_refl _
          · exact mul_le_mul_of_nonneg_right (hmax j hji).le ((hsimplex t).1 j)
      _ = β i := by rw [← mul_sum, (hsimplex t).2, mul_one]
  have hmono : Monotone (fun t => sharePath γ 1 β x0 t i) := by
    refine monotone_nat_of_le_succ fun t => ?_
    rw [hstep' t i]
    refine (le_div_iff₀ (hagg_pos t)).mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left (hagg_le t) ((hsimplex t).1 i)]
  have hvanish : ∀ j, j ≠ i →
      Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 0) := by
    intro j hj
    have hratio : ∀ t, sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i =
        (β j / β i) ^ t * (x0 j / x0 i) := by
      intro t
      induction t with
      | zero =>
        show x0 j / x0 i = (β j / β i) ^ 0 * (x0 j / x0 i)
        simp
      | succ t ih =>
        rw [hstep' t j, hstep' t i, pow_succ]
        have h1 : β j * sharePath γ 1 β x0 t j /
            aggPatience β (sharePath γ 1 β x0 t) /
            (β i * sharePath γ 1 β x0 t i /
              aggPatience β (sharePath γ 1 β x0 t)) =
            (β j / β i) * (sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i) := by
          rw [div_div_div_cancel_right₀ (hagg_pos t).ne', ← div_mul_div_comm]
        rw [h1, ih]
        ring
    have hr0 : (0 : ℝ) ≤ β j / β i := div_nonneg (hβ j).le (hβ i).le
    have hr1 : β j / β i < 1 := (div_lt_one (hβ i)).mpr (hmax j hj)
    have hratio_lim : Tendsto
        (fun t => sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i)
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℕ => (β j / β i) ^ t * (x0 j / x0 i))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
          (x0 j / x0 i)
      exact hlim.congr (fun t => (hratio t).symm)
    refine squeeze_zero (fun t => (hsimplex t).1 j) (fun t => ?_) hratio_lim
    have hi_le : sharePath γ 1 β x0 t i ≤ 1 := by
      have h := single_le_sum (fun j _ => (hsimplex t).1 j) (mem_univ i)
      rwa [(hsimplex t).2] at h
    have hratio_nonneg : 0 ≤ sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i :=
      div_nonneg ((hsimplex t).1 j) ((hsimplex t).1 i)
    calc sharePath γ 1 β x0 t j
        = (sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i) *
            sharePath γ 1 β x0 t i :=
          (div_mul_cancel₀ _ (hpos i hi0 t).ne').symm
      _ ≤ (sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i) * 1 :=
          mul_le_mul_of_nonneg_left hi_le hratio_nonneg
      _ = sharePath γ 1 β x0 t j / sharePath γ 1 β x0 t i := mul_one _
  have hlim_i : Tendsto (fun t => sharePath γ 1 β x0 t i) atTop (𝓝 1) := by
    classical
    have hEq : ∀ t, sharePath γ 1 β x0 t i =
        1 - ∑ j ∈ univ.erase i, sharePath γ 1 β x0 t j := by
      intro t
      have h := Finset.add_sum_erase univ (sharePath γ 1 β x0 t) (mem_univ i)
      rw [(hsimplex t).2] at h
      linarith
    have hlim : Tendsto (fun t => ∑ j ∈ univ.erase i, sharePath γ 1 β x0 t j)
        atTop (𝓝 0) := by
      have h0 : ∀ j ∈ univ.erase i,
          Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 0) := by
        intro j hj
        exact hvanish j (Finset.ne_of_mem_erase hj)
      simpa using tendsto_finset_sum _ h0
    have hsub : Tendsto
        (fun t => (1 : ℝ) - ∑ j ∈ univ.erase i, sharePath γ 1 β x0 t j)
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim
    simp only [sub_zero] at hsub
    exact hsub.congr (fun t => (hEq t).symm)
  exact ⟨hmono, hvanish, hlim_i⟩

/-- **The stationary distribution, honestly.** Full sale: interior stationary exactly
when patience is equal. Equal grant: every one-step image, hence every stationary
division, is above the positive issuance floor. -/
theorem stationary_distribution [Nonempty I] {γ lam : ℝ} {β x : I → ℝ}
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hβ : ∀ i, 0 < β i) (hx : Simplex x) :
    (lam = 1 → (∀ i, 0 < x i) →
        (stepK γ lam β x = x ↔ ∀ i j, β i = β j)) ∧
      (0 < γ → lam < 1 → ∀ i,
        (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ stepK γ lam β x i ∧
          0 < stepK γ lam β x i) ∧
      (stepK γ lam β x = x → 0 < γ → lam < 1 → ∀ i,
        (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ x i ∧ 0 < x i) := by
  have hfloor : ∀ (hγ' : 0 < γ) (hl1' : lam < 1) (i : I),
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ stepK γ lam β x i ∧
        0 < stepK γ lam β x i := by
    intro hγ' hl1' i
    have hn : (0 : ℝ) < (Fintype.card I : ℝ) := card_pos_real (I := I)
    have hf : 0 < (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
      div_pos (div_pos (mul_pos (by linarith) hγ') hn) (by linarith)
    have hle : (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
        stepK γ lam β x i :=
      equal_part_floor γ lam (saveStep β x) hγ hl0
        (saveStep_nonneg β x (fun j => (hβ j).le) hx.1) i
    exact ⟨hle, hf.trans_le hle⟩
  refine ⟨fun hlam hxpos => ?_, hfloor, fun hstat hγ' hl1' i => ?_⟩
  · subst hlam
    exact OwnerWeights.interior_stationary_iff (β := β) (x := x) (γ := γ)
      hβ hxpos hx.2 hγ
  · have h := hfloor hγ' hl1' i
    rwa [hstat] at h

/-- **Governance weights follow the shares.** Equal patience and a rule equal to the
share-weighted vote: the vote never moves. -/
theorem vote_weights_follow [Nonempty I] {γ lam lo c : ℝ} {β x0 : I → ℝ}
    (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hc : 0 < c)
    (hβeq : ∀ i, β i = c) (hx0 : Simplex x0)
    (hlam : lam = votedRule lo x0 x0) :
    ∀ t, votedRule lo (sharePath γ lam β x0 t) (sharePath γ lam β x0 t) =
      votedRule lo x0 x0 := by
  have hl0 : 0 ≤ lam := by
    rw [hlam]
    exact votedRule_nonneg lo x0 x0 hlo0
  have hl1 : lam ≤ 1 := by
    rw [hlam]
    unfold votedRule
    split_ifs <;> linarith
  have hβ : ∀ i, 0 < β i := fun i => by rw [hβeq i]; exact hc
  obtain ⟨hsimplex, -, hstep⟩ := share_dynamics (γ := γ) (lam := lam) (β := β)
    (x0 := x0) hγ hl0 hl1 hβ hx0
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsave : ∀ s : I → ℝ, Simplex s → saveStep β s = s := by
      intro s hs
      have h := GovernedEconomy.equal_weights_keep (c := c) (x := s) hc.ne' hs
      rwa [show (fun _ => c) = β from (funext hβeq).symm] at h
    have hstep' : sharePath γ lam β x0 (t + 1) =
        issue γ lam (sharePath γ lam β x0 t) := by
      funext k
      rw [hstep t k, hsave _ (hsimplex t)]
    have hlam_t : lam = votedRule lo (sharePath γ lam β x0 t)
        (sharePath γ lam β x0 t) := hlam.trans ih.symm
    have hissue : issue γ lam (sharePath γ lam β x0 t) =
        issue γ (votedRule lo (sharePath γ lam β x0 t)
          (sharePath γ lam β x0 t)) (sharePath γ lam β x0 t) :=
      congrArg (fun l => issue γ l (sharePath γ lam β x0 t)) hlam_t
    rw [hstep', hissue]
    exact (ShareWeightedVoting.step_frozen γ lo (sharePath γ lam β x0 t)
      hγ hlo0 hlo1).trans ih

/-- **Unequal patience can flip the vote** (Stage 1127). Equal patience is what
freezes it. -/
theorem vote_can_flip {lo : ℝ} (hlo : lo ≠ 1) :
    let x : Fin 3 → ℝ := ![3 / 10, 3 / 10, 2 / 5]
    let κ : Fin 3 → ℝ := ![1, 1, 3]
    votedRule lo x x = lo ∧ saveStep κ x = ![1 / 6, 1 / 6, 2 / 3] ∧
      votedRule lo (saveStep κ x) (saveStep κ x) = 1 ∧
      votedRule lo (saveStep κ x) (saveStep κ x) ≠ votedRule lo x x :=
  GovernedEconomy.saving_flips_vote (lo := lo) hlo

open Classical in
/-- **Aggregate saving is share-weighted, hence distribution-dependent.** The
aggregate weight is trapped between the extreme type weights, equals `β i` at the
vertex on `i`, and each type obeys Stage 1177's Euler equation with its own factor.
With unequal patience the aggregate law is not distribution-free (contrast Stage
1131). -/
theorem aggregate_saving_heterogeneous {β : I → ℝ} :
    (∀ x : I → ℝ, Simplex x → ∀ B : ℝ, (∀ i, β i ≤ B) →
        aggPatience β x ≤ B) ∧
      (∀ x : I → ℝ, Simplex x → ∀ b : ℝ, (∀ i, b ≤ β i) →
        b ≤ aggPatience β x) ∧
      (∀ i, aggPatience β (fun j => if j = i then (1 : ℝ) else 0) = β i) ∧
      (∀ i j, β i ≠ β j →
        aggPatience β (fun k => if k = i then (1 : ℝ) else 0) ≠
          aggPatience β (fun k => if k = j then (1 : ℝ) else 0)) ∧
      (∀ (A α γc δ a0 : ℝ) (L C : ℕ → ℝ) (t : ℕ) (i : I),
        PartialDepreciationHouseholdSaving.policyCons A α γc (β i) δ a0 L C
            (t + 1) =
          β i * PartialDepreciationHouseholdSaving.grossReturn A α γc δ
              (PartialDepreciationHouseholdSaving.policyWealth A α γc (β i) δ
                a0 L C t) (L t) (C t) *
            PartialDepreciationHouseholdSaving.policyCons A α γc (β i) δ a0
              L C t) := by
  classical
  have hvertex : ∀ i, aggPatience β (fun j => if j = i then (1 : ℝ) else 0) =
      β i := by
    intro i
    unfold aggPatience
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  refine ⟨fun x hx B hB => ?_, fun x hx b hb => ?_, hvertex,
    fun i j hij => ?_, fun A α γc δ a0 L C t i => ?_⟩
  · calc aggPatience β x ≤ ∑ i, B * x i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB i) (hx.1 i)
      _ = B := by rw [← mul_sum, hx.2, mul_one]
  · calc b = ∑ i, b * x i := by rw [← mul_sum, hx.2, mul_one]
      _ ≤ aggPatience β x :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hx.1 i)
  · rw [hvertex i, hvertex j]
    exact hij
  · exact PartialDepreciationHouseholdSaving.euler_partial A α γc (β i) δ a0
      L C t

/-- **NEGATIVE: no interior stationary division under unequal patience** in the
full-sale dynamics; above-average patience strictly gains share. -/
theorem no_interior_stationary_unequal [Nonempty I] {γ : ℝ} {β x : I → ℝ}
    (hγ : 0 ≤ γ) (hβ : ∀ i, 0 < β i) (hx : Simplex x)
    (hxpos : ∀ i, 0 < x i) :
    (∀ i j, β i ≠ β j → stepK γ 1 β x ≠ x) ∧
      (∀ i, aggPatience β x < β i → x i < stepK γ 1 β x i) := by
  refine ⟨fun i j hij hstat => ?_, fun i hi => ?_⟩
  · have heq := (OwnerWeights.interior_stationary_iff (β := β) (x := x)
      (γ := γ) hβ hxpos hx.2 hγ).mp hstat
    exact hij (heq i j)
  · exact StationaryDividendBoundaries.unequal_patience_excluded (β := β)
      (x := x) (γ := γ) hβ hxpos hγ i hi

/-- **Governance corollary: caps bind eventually, unless issuance offsets
concentration.** Full sale: the most patient type's share exceeds any cap below one
at some date. Equal grant: every type is held above the issuance floor. -/
theorem cap_binds_eventually [Nonempty I] {γ κ : ℝ} {β x0 : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) (hκ : κ < 1) :
    (∃ t, κ < sharePath γ 1 β x0 t i) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam < 1 → 0 < γ → ∀ t j,
        (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
            sharePath γ lam β x0 (t + 1) j ∧
          0 < sharePath γ lam β x0 (t + 1) j) := by
  refine ⟨?_, fun lam hl0 hl1 hγ' t j => ?_⟩
  · have hlim := (patient_concentration (γ := γ) (β := β) (x0 := x0) (i := i)
      hγ hβ hx0 hi0 hmax).2.2
    exact (hlim.eventually (eventually_gt_nhds hκ)).exists
  · obtain ⟨hsimplex, -, hstep⟩ := share_dynamics (γ := γ) (lam := lam)
      (β := β) (x0 := x0) hγ'.le hl0 hl1.le hβ hx0
    have hn : (0 : ℝ) < (Fintype.card I : ℝ) := card_pos_real (I := I)
    have hf : 0 < (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
      div_pos (div_pos (mul_pos (by linarith) hγ') hn) (by linarith)
    have hle : (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
        sharePath γ lam β x0 (t + 1) j := by
      rw [hstep t j]
      exact equal_part_floor γ lam (saveStep β (sharePath γ lam β x0 t))
        hγ'.le hl0
        (saveStep_nonneg β (sharePath γ lam β x0 t) (fun k => (hβ k).le)
          (hsimplex t).1) j
    exact ⟨hle, hf.trans_le hle⟩

end UnequalPatienceComputeGE

#print axioms UnequalPatienceComputeGE.sharePath
#print axioms UnequalPatienceComputeGE.aggPatience
#print axioms UnequalPatienceComputeGE.share_dynamics
#print axioms UnequalPatienceComputeGE.patient_concentration
#print axioms UnequalPatienceComputeGE.stationary_distribution
#print axioms UnequalPatienceComputeGE.vote_weights_follow
#print axioms UnequalPatienceComputeGE.vote_can_flip
#print axioms UnequalPatienceComputeGE.aggregate_saving_heterogeneous
#print axioms UnequalPatienceComputeGE.no_interior_stationary_unequal
#print axioms UnequalPatienceComputeGE.cap_binds_eventually
