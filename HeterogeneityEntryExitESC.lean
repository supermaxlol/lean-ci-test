/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import HeterogeneousFirmTechnology
import ESCBookBudgetDynamics

/-!
# Heterogeneity, entry/exit and ESC match (Stage 1777)

Integrated in v2.34. Residual 9 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1777. Stage 1770
is imported, and `canonical_tuple_active_sector_esc` states
the active set, sector allocation and ESC conclusions at the
canonical tuple itself, applying Stage 1770
`equilibrium_derived_coordinates`. The entry, exit and ESC
quantity legs below are still stated locally.
Identification of the local firm population with the canonical
tuple is OPEN: the local population carries productivity,
fixed cost, capacity, entry cost and salvage per firm, while
Stage 1770 primitives carry only entry cost and sector
technology per sector, with no productivity, fixed cost,
capacity or salvage field, and its active set is a boolean
coordinate constrained by entry cost against claim-price-valued
sector technology, not the free-entry finset derived here.
`canonical_tuple_bridge` additionally records Stage 1770's
strong joint equilibrium witness as non-vacuity only; it does
not identify the local headline with that tuple.

**Canonical discipline.** Primitives (supplied, legitimately): the
firm population `P` of Stage 1368 (productivity, fixed cost,
capacity, entry cost, salvage per firm) and the amortisation
horizon `T`. Derived outcomes (never supplied fields): the active
set, the entry set, aggregate active capacity, aggregate input
requirement, and the ESC clearing quantities built from them.
Prices `p, w` are arguments of the derived maps, not fields of a
supplied population: this stage derives *who is in* at given
prices, and does not claim a clearing price exists.

**Headline (PARTIAL).** `heterogeneity_entry_exit_esc_PARTIAL`:
the entry set is the unique finset of firms whose operating
surplus covers amortised entry cost (free entry on both sides:
non-negative net entry profit inside, strictly negative outside),
it is contained in the active set when entry costs are
non-negative, membership in the active set is the Stage 1368
productivity cutoff, and the ESC quantities constructed from the
derived aggregates match the tuple accounts: price, quantity
(active capacity), wage, labour (input requirement) and input
bill agree, so the Stage 1252 derived budget receipts are
`psi t * p * activeCapacity` and wages are `w * inputRequirement`,
with no escrow/reserve double counting introduced (those lines
are zero in the construction).

**Kill criterion applied.** Existence of a clearing price pair
`(p, w)` at which the entry set also clears goods/labour markets,
exit/salvage feeding ownership and issuance successors, and
identification with the canonical joint tuple would each need
either new existence mathematics (active-set fixed point coupled
to the price/ownership successor) or a supplied identification
field. Per the kill criterion neither is introduced: the label is
PARTIAL, and the residual is exactly that fixed point plus the
salvage-to-ownership successor. Decision gate G2 (dynamic
entry/exit in the core capstone vs finite fixed population scope
exclusion) is not decided by this draft.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Firm population `P` (technology, fixed/entry/salvage costs, capacities), horizon `T` | Supplied primitives |
| Prices `p, w`, recognition path `psi`, opening ESC stocks `s0` | Arguments / supplied interface, as Stages 1368/1252 take them |
| `activeSet`, `entrySet`, `staySet` and their uniqueness | Derived by definition from primitives and prices |
| Free-entry sign conditions, entry ⊆ active ⊆ stay hysteresis inclusions, price monotonicity of the entry set | Derived in-proof |
| `activeCapacity`, `inputRequirement`, `escQuantities` and the ESC budget-line match | Derived by construction; receipts/wages via Stage 1252 `budget_lines_derived` |
| Active set, sector allocation and ESC conclusions at the Stage 1770 tuple | Derived there, composing Stage 1770 |
| Clearing-price existence; market clearing at the entry set; salvage/exit feeding ownership/issuance; ESC solvency policy; identification of the local population with the canonical tuple | Not claimed; PARTIAL residual, OPEN for the field mismatch stated above |

**NEGATIVE.** Productivity alone does not select: two firms of
equal productivity and capacity with different fixed costs are
separated by some price, the low-fixed-cost firm active and the
other not (Stage 1368 `entry_threshold_heterogeneity`, restated
for the derived active set). Any capstone wording with a single
industry productivity cutoff is therefore false.

**Non-vacuity.** Two firms, productivities `2, 1`, unit capacity,
entry cost `5 / 4`, at `p = 2, w = 1, T = 1`: firm `0` enters,
firm `1` does not, active capacity and the ESC quantity are `1`.

**Status: PARTIAL. Endogenous active/entry set core and ESC
account match at given prices proved; clearing-price existence,
salvage feedback and tuple identification not claimed.**
-/

namespace HeterogeneityEntryExitESC

open HeterogeneousFirmTechnology

attribute [local instance] Classical.propDecidable

/-- Derived active set at prices `p, w`: firms whose operating
surplus at capacity covers fixed cost (Stage 1368 `Active`). Not a
supplied field. -/
noncomputable def activeSet {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) : Finset J :=
  Finset.univ.filter (fun j => 0 ≤ operatingSurplus P p w j)

/-- Derived entry set at prices `p, w` and horizon `T`: firms whose
operating surplus covers amortised entry cost `entryCost j / T`.
This is the free-entry active set; it is derived, not supplied. -/
noncomputable def entrySet {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ) : Finset J :=
  Finset.univ.filter
    (fun j => P.entryCost j / (T : ℝ) ≤ operatingSurplus P p w j)

/-- Derived stay set: incumbent firms whose surplus covers
amortised salvage value, the exit side of the hysteresis band. -/
noncomputable def staySet {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ) : Finset J :=
  Finset.univ.filter
    (fun j => P.salvage j / (T : ℝ) ≤ operatingSurplus P p w j)

/-- Net entry profit: operating surplus less amortised entry cost. -/
noncomputable def netEntryProfit {J : Type*} (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ) (j : J) : ℝ :=
  operatingSurplus P p w j - P.entryCost j / (T : ℝ)

/-- Aggregate capacity of the derived entry set. -/
noncomputable def activeCapacity {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ entrySet P p w T, P.capacity j

/-- Aggregate input requirement of the derived entry set: capacity
per unit productivity, summed over entrants. -/
noncomputable def inputRequirement {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ entrySet P p w T, P.capacity j / P.productivity j

theorem mem_activeSet {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (j : J) :
    j ∈ activeSet P p w ↔ Active P p w j := by
  simp [activeSet, Active]

theorem mem_entrySet {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ) (j : J) :
    j ∈ entrySet P p w T ↔
      P.entryCost j / (T : ℝ) ≤ operatingSurplus P p w j := by
  simp [entrySet]

theorem mem_staySet {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ) (j : J) :
    j ∈ staySet P p w T ↔
      P.salvage j / (T : ℝ) ≤ operatingSurplus P p w j := by
  simp [staySet]

/-- **The entry set is derived, hence unique.** Any finset
satisfying the free-entry membership condition at these prices
equals `entrySet`; the active population is an output, and two
different supplied populations cannot both be the answer. -/
theorem entrySet_unique {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ) (A : Finset J)
    (hA : ∀ j, j ∈ A ↔
      P.entryCost j / (T : ℝ) ≤ operatingSurplus P p w j) :
    A = entrySet P p w T :=
  Finset.ext fun j => by rw [mem_entrySet]; exact hA j

/-- **Free entry, both sides.** Net entry profit is non-negative
exactly on the entry set and strictly negative off it: no entrant
loses on entry, no non-entrant could profit by entering. -/
theorem free_entry {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ) :
    (∀ j ∈ entrySet P p w T, 0 ≤ netEntryProfit P p w T j) ∧
    (∀ j ∉ entrySet P p w T, netEntryProfit P p w T j < 0) := by
  constructor
  · intro j hj
    have h := (mem_entrySet P p w T j).mp hj
    unfold netEntryProfit
    linarith
  · intro j hj
    have h : ¬ P.entryCost j / (T : ℝ) ≤ operatingSurplus P p w j :=
      fun hle => hj ((mem_entrySet P p w T j).mpr hle)
    unfold netEntryProfit
    linarith [not_le.mp h]

/-- **Hysteresis inclusions.** With non-negative entry costs every
entrant is active; with salvage weakly below entry cost every
entrant would also stay. The band between entry and exit
thresholds is where incumbency, not price alone, decides. -/
theorem entry_subset_active_stay {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ)
    (hentry : ∀ j, 0 ≤ P.entryCost j)
    (hsalv : ∀ j, P.salvage j ≤ P.entryCost j) :
    entrySet P p w T ⊆ activeSet P p w ∧
    entrySet P p w T ⊆ staySet P p w T := by
  constructor
  · intro j hj
    have h := (mem_entrySet P p w T j).mp hj
    have hnonneg : 0 ≤ P.entryCost j / (T : ℝ) :=
      div_nonneg (hentry j) (Nat.cast_nonneg T)
    exact (mem_activeSet P p w j).mpr (by unfold Active; linarith)
  · intro j hj
    have h := (mem_entrySet P p w T j).mp hj
    have hle : P.salvage j / (T : ℝ) ≤ P.entryCost j / (T : ℝ) :=
      div_le_div_of_nonneg_right (hsalv j) (Nat.cast_nonneg T)
    exact (mem_staySet P p w T j).mpr (le_trans hle h)

/-- **Entry set is monotone in output price.** At non-negative
capacities a higher price never expels an entrant. -/
theorem entrySet_mono_price {J : Type*} [Fintype J]
    (P : FirmPopulation J) {p p' w : ℝ} (T : ℕ) (hp : p ≤ p')
    (hcap : ∀ j, 0 ≤ P.capacity j) :
    entrySet P p w T ⊆ entrySet P p' w T := by
  intro j hj
  have h := (mem_entrySet P p w T j).mp hj
  have hmono : operatingSurplus P p w j ≤ operatingSurplus P p' w j := by
    unfold operatingSurplus
    have := mul_le_mul_of_nonneg_right
      (sub_le_sub_right hp (unitCost P w j)) (hcap j)
    linarith
  exact (mem_entrySet P p' w T j).mpr (le_trans h hmono)

/-- **Active-set membership is the firm-specific cutoff**
(Stage 1368 `active_iff_cutoff` at the derived set). -/
theorem mem_activeSet_iff_cutoff {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (j : J)
    (hθ : 0 < P.productivity j) (hcap : 0 < P.capacity j)
    (hd : 0 < p - P.fixedCost j / P.capacity j) :
    j ∈ activeSet P p w ↔
      w / (p - P.fixedCost j / P.capacity j) ≤ P.productivity j := by
  rw [mem_activeSet]
  exact active_iff_cutoff P p w j hθ hcap hd

/-- ESC clearing quantities constructed from the derived
aggregates: price `p`, quantity active capacity, wage `w`, labour
the input requirement, input bill `w` times that requirement,
distributions total net entry profit of entrants, serviceable
capacity exactly on the entry set, and every reserve/escrow/
finance line zero, so no unit is counted twice. -/
noncomputable def escQuantities {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ) :
    ESCBookBudgetDynamics.ClearingQuantities J where
  p := p
  C := activeCapacity P p w T
  labour := inputRequirement P p w T
  wage := w
  inputBill := w * inputRequirement P p w T
  maintenance := 0
  capex := 0
  financeIn := 0
  distributions :=
    ∑ j ∈ entrySet P p w T, netEntryProfit P p w T j
  resale := 0
  reserveIn := 0
  reserveDraw := 0
  escrowIn := 0
  escrowOut := 0
  falseSettled := 0
  nextServiceable :=
    fun j => if j ∈ entrySet P p w T then P.capacity j else 0
  newEvents := []
  nextDispute := DisputeFinality.init

/-- **ESC account match.** The constructed quantities carry the
derived price/quantity/wage/labour/input-bill coordinates, and
the Stage 1252 derived budget lines at those quantities are
receipts `psi t * p * activeCapacity` and wages
`w * inputRequirement`. -/
theorem esc_match {J : Type*} [Fintype J] (P : FirmPopulation J)
    (p w : ℝ) (T : ℕ)
    (s0 : ESCBookBudgetDynamics.DatedStocks J) (psi : ℕ → ℝ)
    (t : ℕ) :
    (escQuantities P p w T).p = p ∧
    (escQuantities P p w T).C = activeCapacity P p w T ∧
    (escQuantities P p w T).wage = w ∧
    (escQuantities P p w T).labour = inputRequirement P p w T ∧
    (escQuantities P p w T).inputBill
      = w * (escQuantities P p w T).labour ∧
    (ESCBookBudgetDynamics.budgetOf s0 psi
        (fun _ => escQuantities P p w T)).receipts t
      = psi t * p * activeCapacity P p w T ∧
    (ESCBookBudgetDynamics.budgetOf s0 psi
        (fun _ => escQuantities P p w T)).wages t
      = w * inputRequirement P p w T := by
  obtain ⟨hrec, hwage, -, -, -, -, -, -⟩ :=
    ESCBookBudgetDynamics.budget_lines_derived s0 psi
      (fun _ => escQuantities P p w T) t
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simpa [escQuantities] using hrec
  · simpa [escQuantities] using hwage

/-- **Headline (PARTIAL).** At given prices the free-entry set is
the unique derived active population, entrants are active and
would stay, active membership is the firm-specific productivity
cutoff, aggregate active capacity is non-negative, and the ESC
accounts match the derived aggregates. Clearing-price existence
and salvage feedback into ownership are not claimed (kill
criterion above). -/
theorem heterogeneity_entry_exit_esc_PARTIAL {J : Type*} [Fintype J]
    (P : FirmPopulation J) (p w : ℝ) (T : ℕ)
    (hcap : ∀ j, 0 ≤ P.capacity j)
    (hentry : ∀ j, 0 ≤ P.entryCost j)
    (hsalv : ∀ j, P.salvage j ≤ P.entryCost j)
    (s0 : ESCBookBudgetDynamics.DatedStocks J) (psi : ℕ → ℝ)
    (t : ℕ) :
    (∀ A : Finset J, (∀ j, j ∈ A ↔
        P.entryCost j / (T : ℝ) ≤ operatingSurplus P p w j) →
      A = entrySet P p w T) ∧
    (∀ j ∈ entrySet P p w T, 0 ≤ netEntryProfit P p w T j) ∧
    (∀ j ∉ entrySet P p w T, netEntryProfit P p w T j < 0) ∧
    entrySet P p w T ⊆ activeSet P p w ∧
    entrySet P p w T ⊆ staySet P p w T ∧
    0 ≤ activeCapacity P p w T ∧
    (escQuantities P p w T).C = activeCapacity P p w T ∧
    (ESCBookBudgetDynamics.budgetOf s0 psi
        (fun _ => escQuantities P p w T)).receipts t
      = psi t * p * activeCapacity P p w T ∧
    (ESCBookBudgetDynamics.budgetOf s0 psi
        (fun _ => escQuantities P p w T)).wages t
      = w * inputRequirement P p w T := by
  obtain ⟨hfree_in, hfree_out⟩ := free_entry P p w T
  obtain ⟨hsub_active, hsub_stay⟩ :=
    entry_subset_active_stay P p w T hentry hsalv
  obtain ⟨-, hC, -, -, -, hrec, hwage⟩ := esc_match P p w T s0 psi t
  exact ⟨fun A hA => entrySet_unique P p w T A hA, hfree_in,
    hfree_out, hsub_active, hsub_stay,
    Finset.sum_nonneg fun j _ => hcap j, hC, hrec, hwage⟩

/-- **NEGATIVE.** Productivity alone does not select the active
set: equal productivity and capacity, strictly lower fixed cost,
and some price separates the two firms in the derived active set
(Stage 1368 `entry_threshold_heterogeneity`). -/
theorem productivity_not_selection_NEGATIVE {J : Type*} [Fintype J]
    (P : FirmPopulation J) (w : ℝ) (i j : J)
    (hθ : P.productivity i = P.productivity j)
    (hcap : P.capacity i = P.capacity j)
    (hcap0 : 0 < P.capacity i)
    (hF : P.fixedCost i < P.fixedCost j) :
    ∃ p : ℝ, i ∈ activeSet P p w ∧ j ∉ activeSet P p w := by
  obtain ⟨p, hi, hj⟩ :=
    entry_threshold_heterogeneity P w i j hθ hcap hcap0 hF
  exact ⟨p, (mem_activeSet P p w i).mpr hi,
    fun hjmem => hj ((mem_activeSet P p w j).mp hjmem)⟩

/-- Concrete two-firm population for the witness. -/
noncomputable def witnessPopulation : FirmPopulation (Fin 2) :=
  ⟨![2, 1], ![0, 0], ![1, 1], ![5 / 4, 5 / 4], ![0, 0]⟩

/-- **Non-vacuity witness.** At `p = 2, w = 1, T = 1` the
productivity-`2` firm enters, the productivity-`1` firm does not,
and active capacity equals the ESC quantity `1`. -/
theorem witness_concrete :
    (0 : Fin 2) ∈ entrySet witnessPopulation 2 1 1 ∧
    (1 : Fin 2) ∉ entrySet witnessPopulation 2 1 1 ∧
    activeCapacity witnessPopulation 2 1 1 = 1 ∧
    (escQuantities witnessPopulation 2 1 1).C = 1 := by
  have h0 : (0 : Fin 2) ∈ entrySet witnessPopulation 2 1 1 := by
    rw [mem_entrySet]
    norm_num [witnessPopulation, operatingSurplus, unitCost]
  have h1 : (1 : Fin 2) ∉ entrySet witnessPopulation 2 1 1 := by
    rw [mem_entrySet]
    norm_num [witnessPopulation, operatingSurplus, unitCost]
  have hset : entrySet witnessPopulation 2 1 1 = {0} := by
    ext j
    fin_cases j
    · simp [h0]
    · simp [h1]
  refine ⟨h0, h1, ?_, ?_⟩
  · unfold activeCapacity
    rw [hset]
    simp [witnessPopulation]
  · show activeCapacity witnessPopulation 2 1 1 = 1
    unfold activeCapacity
    rw [hset]
    simp [witnessPopulation]

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. This does not identify
the headline above with that tuple. Identification is OPEN. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

/-- **Active set, sector allocation and ESC at the Stage
1770 canonical tuple.** At any Stage 1770 joint equilibrium,
at every date a sector is active exactly when its entry cost
is covered by claim-price-valued sector technology, sector
allocations are non-negative and sum to productive capital,
and ESC liabilities equal productive plus compute capital.
This applies Stage 1770 `equilibrium_derived_coordinates` for
the ESC leg; the free-entry set of this stage is not thereby
identified with the canonical active coordinate. -/
theorem canonical_tuple_active_sector_esc
    {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
    {par : CanonicalJointTuple.Primitives I J}
    {z : ℕ → CanonicalJointTuple.JointState I G J}
    (h : CanonicalJointTuple.JointEquilibrium par z) (t : ℕ) :
    (∀ j, (z t).active j = true
      ↔ par.entryCost j ≤ (z t).ph * par.sectorTech j) ∧
    (∀ j, 0 ≤ (z t).sector j) ∧
    ∑ j, (z t).sector j = (z t).K ∧
    (z t).escLiabilities = (z t).K + (z t).Kc := by
  obtain ⟨-, -, -, -, hesc, -⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates h t
  exact ⟨(h.date t).active_iff, (h.date t).sector_nonneg,
    (h.date t).sector_sum, hesc⟩

#print axioms
  HeterogeneityEntryExitESC.canonical_tuple_active_sector_esc

end HeterogeneityEntryExitESC

#print axioms
  HeterogeneityEntryExitESC.heterogeneity_entry_exit_esc_PARTIAL
#print axioms
  HeterogeneityEntryExitESC.productivity_not_selection_NEGATIVE
#print axioms HeterogeneityEntryExitESC.witness_concrete
#print axioms HeterogeneityEntryExitESC.canonical_tuple_bridge
