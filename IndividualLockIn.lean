/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ExitPrimitive
import EndogenousStationaryGE
import EqualPatienceFrozen

/-!
# Individual lock-in (Stage 1304)

Stage 1303 supplied the exit primitive: incumbent value `vA i`,
alternative value `vB i`, exit cost `exitCost i`, gain
`g i = vB i - vA i`, staying iff `g i ≤ exitCost i`. This stage
proves the individual statement the roadmap asks for: when the
cost of leaving exceeds the gain, staying is optimal even though
the alternative is better gross of cost (`staying_optimal`), and
when every agent's gain is below their cost, no individual move
reaches the alternative even if it is better in aggregate
(`aggregate_better_unreachable`). Composed with Stage 1131: any
division of stationary capital `Ks` is a stationary equilibrium
(`distribution_free`), so an incumbent frozen split remains chosen
against a gross-better split for the gaining agent when that
agent's gain is below their exit cost
(`frozen_split_remains_chosen`). Stage 1258's equal-patience
frozen split `(3/4, 1/4)` is the same phenomenon in share space:
the path is constant, and here the gaining agent also declines
to move individually at exit cost above the gain
(`frozen_split_witness`).

Correction to the design sketch, stated plainly: an equal split
is not Pareto-better than an unequal split of the same total —
the larger holder loses gross. What is true, and proved, is
aggregate: the equal split has the higher product of holdings
(`3/16 < 1/4` at the witness, the log-welfare comparison in
product form), the gaining agent's gain is positive, and that
agent still stays when the exit cost exceeds the gain. A
genuinely Pareto-better alternative is covered by
`aggregate_better_unreachable` whenever every gain is below
every cost; the frozen-split witness is aggregate-better, not
Pareto-better, and is labelled so.

Two NEGATIVEs. `lockin_not_inefficiency_proof`: staying is
optimal given the cost — net of cost, switching loses — so
observed staying does not prove inefficient choice; the
inefficiency, if any, is in the cost's source, and whether the
cost is destroyed or transferred changes total welfare by
exactly the cost (Stage 1303 `exit_cost_not_transfer`), so no
welfare verdict follows from staying alone.
`small_cost_no_lockin`: gain above cost moves. Lock-in is a
band, not a trap for all gains.

**Results.** `staying_optimal`, `lockedIn_of_cost_gt_gain`,
`aggregate_better_unreachable`, `frozen_split_remains_chosen`;
NEGATIVE `lockin_not_inefficiency_proof`, NEGATIVE
`small_cost_no_lockin`; `transfer_tax_witness` (10 percent
transfer tax: holdings `100`, tax `10`, gain `6` stays with net
`-4` from moving, gain `12` leaves), `frozen_split_witness`
(`Ks = 100` at `A = 40, α = β = 1/2`, division `(75, 25)`
against `(50, 50)`, gaining agent's gain `25` below exit cost
`30`, both divisions stationary by Stage 1131).

**Built on.** Stage 1303 (`ExitPrimitive.gain`, `Stays`,
`Leaves`, `LockedIn`, `stays_iff_gain_le`,
`leaves_iff_gain_gt`, `exit_cost_not_transfer`), Stage 1131
(`EndogenousStationaryGE.distribution_free`, `Ks`), Stage 1258
(`EqualPatienceFrozen.equal_patience_witness`).

**Status: PARTIAL.** The headline is proved as stated for the
supplied values and costs; values and exit costs are primitives
(1303), not derived. Draft, not yet compiled; CI is the first
compiler. Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** Coordination lock-in (1305), inability to
afford the cost (1306), governance protection of the incumbent
(1307), or that any observed staying is inefficient — the first
NEGATIVE is exactly that this does not follow.
-/

namespace IndividualLockIn

variable {I : Type*}

/-- **Staying is optimal when cost exceeds gain.** If
`gain vA vB i < exitCost i` then the agent stays, does not
leave, and switching would lose exactly `exitCost i - gain`
net: `vB i - exitCost i < vA i`. This holds whatever the sign
of the gain; with positive gain it is lock-in
(`lockedIn_of_cost_gt_gain`). -/
theorem staying_optimal (vA vB exitCost : I → ℝ) (i : I)
    (h : ExitPrimitive.gain vA vB i < exitCost i) :
    ExitPrimitive.Stays vA vB exitCost i ∧
    ¬ ExitPrimitive.Leaves vA vB exitCost i ∧
    vB i - exitCost i < vA i := by
  have hstay : ExitPrimitive.Stays vA vB exitCost i :=
    (ExitPrimitive.stays_iff_gain_le vA vB exitCost i).2 h.le
  refine ⟨hstay, ?_, ?_⟩
  · intro hleave
    exact absurd hstay
      ((ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).2.1
        hleave)
  · unfold ExitPrimitive.gain at h
    linarith

#print axioms IndividualLockIn.staying_optimal

/-- **Lock-in from cost above positive gain.** Better gross,
stays anyway: the roadmap headline in Stage 1303 vocabulary. -/
theorem lockedIn_of_cost_gt_gain (vA vB exitCost : I → ℝ) (i : I)
    (hgain : 0 < ExitPrimitive.gain vA vB i)
    (h : ExitPrimitive.gain vA vB i < exitCost i) :
    ExitPrimitive.LockedIn vA vB exitCost i ∧
    vA i < vB i ∧ vB i - exitCost i < vA i := by
  refine ⟨⟨hgain, (staying_optimal vA vB exitCost i h).1⟩, ?_,
    (staying_optimal vA vB exitCost i h).2.2⟩
  unfold ExitPrimitive.gain at hgain
  linarith

#print axioms IndividualLockIn.lockedIn_of_cost_gt_gain

/-- **Aggregate-better alternative unreachable by individual
moves.** If every agent's gain is below their exit cost, every
agent stays — even when the alternative is better in aggregate
(`∑ i, vB i > ∑ i, vA i`, which includes the Pareto case where
every gain is positive). Individual optimality and aggregate
improvement coexist; reaching the alternative needs a
coordinated move, a lower cost, or compensation, none of which
is an individual deviation. -/
theorem aggregate_better_unreachable [Fintype I]
    (vA vB exitCost : I → ℝ)
    (hagg : ∑ i, vA i < ∑ i, vB i)
    (h : ∀ i, ExitPrimitive.gain vA vB i < exitCost i) :
    (∀ i, ExitPrimitive.Stays vA vB exitCost i) ∧
    (∀ i, ¬ ExitPrimitive.Leaves vA vB exitCost i) ∧
    ∑ i, vA i < ∑ i, vB i :=
  ⟨fun i => (staying_optimal vA vB exitCost i (h i)).1,
   fun i => (staying_optimal vA vB exitCost i (h i)).2.1, hagg⟩

#print axioms IndividualLockIn.aggregate_better_unreachable

/-- **Frozen split remains chosen.** Stage 1131: both divisions
`h` and `h'` of stationary capital `Ks A α β` are stationary
equilibria with the same aggregate capital at every date
(`distribution_free`). If every household's gain from the
alternative division, valued at holdings, is below their exit
cost, every household stays at the incumbent division: the
frozen split is an equilibrium and is not left individually,
whatever the alternative division's aggregate properties. -/
theorem frozen_split_remains_chosen {ι : Type*} [Fintype ι]
    {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β)
    (h h' : JointHouseholdSaving.Households ι
      (EndogenousStationaryGE.Ks A α β))
    (exitCost : ι → ℝ)
    (hcost : ∀ i, ExitPrimitive.gain h.k0 h'.k0 i < exitCost i)
    (t : ℕ) :
    (∀ i, ExitPrimitive.Stays h.k0 h'.k0 exitCost i) ∧
    ∑ i, JointHouseholdSaving.kap A α β
        (EndogenousStationaryGE.Ks A α β) h i t
      = ∑ i, JointHouseholdSaving.kap A α β
        (EndogenousStationaryGE.Ks A α β) h' i t ∧
    (∀ i, JointHouseholdSaving.kap A α β
        (EndogenousStationaryGE.Ks A α β) h i t = h.k0 i) ∧
    (∀ i, JointHouseholdSaving.kap A α β
        (EndogenousStationaryGE.Ks A α β) h' i t = h'.k0 i) := by
  obtain ⟨hsum, hkap, hkap'⟩ :=
    EndogenousStationaryGE.distribution_free (A := A) (α := α)
      (β := β) (ι := ι) hA hα hα1 hβ h h' t
  exact ⟨fun i => (staying_optimal h.k0 h'.k0 exitCost i
    (hcost i)).1, hsum, hkap, hkap'⟩

#print axioms IndividualLockIn.frozen_split_remains_chosen

/-- **NEGATIVE: lock-in is not an inefficiency proof.** An agent
locked in at positive gain below cost is choosing optimally
given the cost: switching nets strictly less than staying. And
the welfare accounting depends on the cost's source — destroyed
versus transferred totals differ by exactly the cost (Stage
1303) — so observed staying, by itself, proves neither
inefficient choice nor a welfare loss. The inefficiency, if
any, is in why the cost exists. -/
theorem lockin_not_inefficiency_proof (vA vB exitCost : I → ℝ)
    (i : I)
    (hgain : 0 < ExitPrimitive.gain vA vB i)
    (h : ExitPrimitive.gain vA vB i < exitCost i) :
    ExitPrimitive.LockedIn vA vB exitCost i ∧
    vB i - exitCost i < vA i ∧
    ExitPrimitive.switchTotalTransferred (vB i) (exitCost i)
        - ExitPrimitive.switchTotalDestroyed (vB i) (exitCost i)
      = exitCost i ∧
    0 < exitCost i := by
  obtain ⟨hlock, -, hnet⟩ :=
    lockedIn_of_cost_gt_gain vA vB exitCost i hgain h
  exact ⟨hlock, hnet,
    (ExitPrimitive.exit_cost_not_transfer (vB i)
      (exitCost i)).1, lt_trans hgain h⟩

#print axioms IndividualLockIn.lockin_not_inefficiency_proof

/-- **NEGATIVE: small cost, no lock-in.** Gain strictly above
exit cost leaves, and is not locked in. Lock-in is the band
`(0, exitCost i]` of Stage 1303, not a trap for all gains:
raise the gain or cut the cost past the band edge and the
agent moves. -/
theorem small_cost_no_lockin (vA vB exitCost : I → ℝ) (i : I)
    (h : exitCost i < ExitPrimitive.gain vA vB i) :
    ExitPrimitive.Leaves vA vB exitCost i ∧
    ¬ ExitPrimitive.LockedIn vA vB exitCost i := by
  refine ⟨(ExitPrimitive.leaves_iff_gain_gt vA vB exitCost i).1.2
    h, ?_⟩
  rw [ExitPrimitive.lockedIn_iff]
  rintro ⟨-, hle⟩
  linarith

#print axioms IndividualLockIn.small_cost_no_lockin

/-- **Non-vacuity witness: 10 percent transfer tax.** Holdings
value `100`, transfer tax `10` (10 percent of holdings). A
better arrangement worth `106` — gain `6`, below the tax —
leaves the agent locked in: moving nets `96`, a loss of `4`
against staying. A better arrangement worth `112` — gain `12`,
above the tax — is taken: moving nets `102`. Every hypothesis
of the headline is discharged with numbers, both sides of the
band edge. -/
theorem transfer_tax_witness :
    (∀ i : Fin 1, ExitPrimitive.gain (fun _ => 100)
      (fun _ => 106) i = 6) ∧
    (∀ i : Fin 1, ExitPrimitive.LockedIn (fun _ => 100)
      (fun _ => 106) (fun _ => 10) i) ∧
    (106 : ℝ) - 10 = 96 ∧ (96 : ℝ) - 100 = -4 ∧
    (∀ i : Fin 1, ExitPrimitive.Leaves (fun _ => 100)
      (fun _ => 112) (fun _ => 10) i) ∧
    (112 : ℝ) - 10 = 102 ∧ (10 : ℝ) = 100 / 10 := by
  refine ⟨fun i => by unfold ExitPrimitive.gain; norm_num,
    fun i => ?_, by norm_num, by norm_num, fun i => ?_,
    by norm_num, by norm_num⟩
  · exact (lockedIn_of_cost_gt_gain _ _ _ i (by
      unfold ExitPrimitive.gain; norm_num) (by
      unfold ExitPrimitive.gain; norm_num)).1
  · exact (small_cost_no_lockin _ _ _ i (by
      unfold ExitPrimitive.gain; norm_num)).1

#print axioms IndividualLockIn.transfer_tax_witness

/-- Stationary capital at the witness parameters:
`Ks 40 (1/2) (1/2) = ((1/2)(1/2)40)^(1/(1-1/2)) = 10^2 = 100`. -/
theorem ks_witness :
    EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2) = 100 := by
  unfold EndogenousStationaryGE.Ks
  have h1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have h2 : (1 / 2 : ℝ) * (1 / 2) * 40 = 10 := by norm_num
  rw [h1, h2]
  norm_num [Real.rpow_two]

#print axioms IndividualLockIn.ks_witness

/-- Incumbent division of the witness stationary capital:
labour `(1/2, 1/2)`, holdings `(75, 25)` of `Ks = 100`. -/
noncomputable def incumbentDivision :
    JointHouseholdSaving.Households (Fin 2)
      (EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2)) where
  ℓ := ![1 / 2, 1 / 2]
  k0 := ![75, 25]
  ℓ_nonneg := by intro i; fin_cases i <;> norm_num
  k0_nonneg := by intro i; fin_cases i <;> norm_num
  has := by intro i; fin_cases i <;> norm_num
  ℓ_sum := by norm_num [Fin.sum_univ_two]
  k0_sum := by rw [ks_witness]; norm_num [Fin.sum_univ_two]

#print axioms IndividualLockIn.incumbentDivision

/-- Alternative division: holdings `(50, 50)` of the same
`Ks = 100`. Aggregate-better in product (log-welfare) terms,
not Pareto-better: household `0` loses gross, household `1`
gains `25`. -/
noncomputable def equalDivision :
    JointHouseholdSaving.Households (Fin 2)
      (EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2)) where
  ℓ := ![1 / 2, 1 / 2]
  k0 := ![50, 50]
  ℓ_nonneg := by intro i; fin_cases i <;> norm_num
  k0_nonneg := by intro i; fin_cases i <;> norm_num
  has := by intro i; fin_cases i <;> norm_num
  ℓ_sum := by norm_num [Fin.sum_univ_two]
  k0_sum := by rw [ks_witness]; norm_num [Fin.sum_univ_two]

#print axioms IndividualLockIn.equalDivision

/-- **Frozen-split witness.** At `A = 40, α = β = 1/2`,
`Ks = 100`. Both divisions `(75, 25)` and `(50, 50)` are
stationary (Stage 1131 `distribution_free`: same aggregate,
holdings constant). The equal division is aggregate-better in
product terms (`75 * 25 = 1875 < 2500 = 50 * 50`, the
log-welfare comparison), household `1` gains `25` gross — and
at exit cost `30` every household stays: the frozen split
remains chosen. Stage 1258's share-space twin: equal patience,
split `(3/4, 1/4)`, path constant at every date. -/
theorem frozen_split_witness :
    EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2) = 100 ∧
    (∀ i, ExitPrimitive.Stays incumbentDivision.k0
      equalDivision.k0 (fun _ => 30) i) ∧
    ExitPrimitive.gain incumbentDivision.k0 equalDivision.k0 1
      = 25 ∧
    ExitPrimitive.LockedIn incumbentDivision.k0
      equalDivision.k0 (fun _ => 30) 1 ∧
    (75 : ℝ) * 25 < 50 * 50 ∧
    (∀ t, ∑ i, JointHouseholdSaving.kap 40 (1 / 2) (1 / 2)
        (EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2))
        incumbentDivision i t
      = ∑ i, JointHouseholdSaving.kap 40 (1 / 2) (1 / 2)
        (EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2))
        equalDivision i t) ∧
    (∀ t, EqualPatienceFrozen.sharePathOf
        EqualPatienceFrozen.witnessParams
        EqualPatienceFrozen.witnessConstitution (1 / 4)
        ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4]) := by
  have hcost : ∀ i, ExitPrimitive.gain incumbentDivision.k0
      equalDivision.k0 i < (fun _ => (30 : ℝ)) i := by
    intro i
    fin_cases i <;>
      · unfold ExitPrimitive.gain incumbentDivision equalDivision
        norm_num
  obtain ⟨hstay, hsum, -, -⟩ :=
    frozen_split_remains_chosen (A := 40) (α := 1 / 2)
      (β := 1 / 2) (ι := Fin 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) incumbentDivision
      equalDivision (fun _ => 30) hcost 0
  refine ⟨ks_witness, hstay, ?_, ?_, by norm_num,
    fun t => ?_,
    EqualPatienceFrozen.equal_patience_witness.2.2.2.2.2.2.1⟩
  · unfold ExitPrimitive.gain incumbentDivision equalDivision
    norm_num
  · exact (lockedIn_of_cost_gt_gain _ _ _ 1 (by
      unfold ExitPrimitive.gain incumbentDivision equalDivision
      norm_num) (hcost 1)).1
  · exact (frozen_split_remains_chosen (A := 40) (α := 1 / 2)
      (β := 1 / 2) (ι := Fin 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) incumbentDivision
      equalDivision (fun _ => 30) hcost t).2.1

#print axioms IndividualLockIn.frozen_split_witness

end IndividualLockIn
