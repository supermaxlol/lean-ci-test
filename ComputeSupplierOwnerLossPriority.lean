/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CreditorPriority
import ComputeLossIncidence
import ComputeFirmBudgetPath
import ComputeReplacementPolicy
import SupplierFee
import EquityDebt

/-!
# Supplier/owner loss priority (Stage 1214)

When a compute enterprise's receipts fall short of what it owes, someone is
not paid in full: operating claimants (suppliers, workers, maintenance),
the replacement reserve that keeps capacity intact, or the owners. A
priority order — a waterfall — decides who. This stage states the
waterfall accounting for the three operating legs and derives the
consequences of each ordering. The order itself is a supplied
institutional choice; what is derived is what any order does and what no
order can do.

**Supplied:** the priority order, the three dues (supplier due is Stage
1149's `inputCost + wages + maintenance` at a date; replacement due is
Stage 1150's required replacement in money terms; owner due is the
distribution/retained claim), and the receipts process. **Derived:**
waterfall payments under each ordering, exhaustion of receipts and of the
statewise shortfall, continuity and replacement tradeoffs, the fee/share
spectrum for supplier compensation, and the default-state criterion for
senior fixed dues.

* `waterfall_exhausts`: payments under the supplier–replacement–owner
  order sum to the smaller of receipts and total dues
  (`CreditorPriority.total_paid`, `split_identity` form), the three
  shortfalls sum to the statewise shortfall, and the shortfall incidence
  exhausts in Stage 1201's sense (`ComputeLossIncidence.Exhausts`).
  Order assigns; the total is conserved.
* `absolute_priority_form`: a junior leg is paid only after every senior
  leg is paid in full (`CreditorPriority.absolute_priority`); below
  supplier dues, replacement and owners receive nothing — the owner
  residual is the first-loss piece under supplier seniority.
* `supplier_seniority_continuity`: in states where receipts cover supplier
  dues but not supplier dues plus the owner claim, supplier seniority
  pays operating claimants in full while owner-first (distributions
  first) leaves a positive operating shortfall — inputs starved, next
  date's production unfunded on the Stage 1149 budget lines. The price
  of continuity is owner incidence concentration.
* `replacement_priority_tradeoff`: replacement seniority funds required
  replacement (Stage 1150) in states where distributions-first leaves a
  positive replacement shortfall; distributions seniority liquidates
  capacity slowly, the waterfall form of Stage 1212's payout boundary.
* `fee_form`: a break-even supplier fee exists exactly when the
  full-pass-through value beats the status quo (`SupplierFee.fee_exists`,
  `fee_needs`). A pure fixed fee is a senior fixed claim with a positive
  shortfall in low-receipt states; a pure share is equity incidence with
  zero shortfall (`ShockIncidence.own_shortfall_zero`). The hybrid fee
  is the spectrum between Stage 1201's two polar structures.
* `optimal_priority_boundary`: under the stated concavity, homogeneity
  and budget conditions, the optimal equity/fixed-claim mix has zero
  fixed claim, uniquely (`EquityDebt.debt_zero_unique`,
  `equity_debt_optimal`). The interest-free structure is the optimum of
  the stated problem, not an assumption; where the conditions fail —
  supplier participation constraints, continuity value — seniority is
  bought at the price named in the NEGATIVEs.
* `senior_fixed_claim_reintroduces_default` (NEGATIVE): any senior fixed
  due above receipts in some state creates a default state there
  (`ShockIncidence.shortfall_pos_iff`, `defaults`;
  `SolvencyByConstruction.fixed_claims_exceed`,
  `ComputeLossIncidence.fixed_claim_incidence_concentrated`) that pure
  share claims do not have (`own_shortfall_zero`, `share_solvent`).
  Seniority buys supplier protection with default risk, signed.
* `priority_not_elimination` (NEGATIVE): no priority order reduces total
  statewise loss. Supplier-first and owner-first waterfalls have the
  same total shortfall, and a waterfall claiming to pay everyone in full
  when receipts fall below total dues violates exhaustion
  (`ComputeLossIncidence.incidence_not_elimination`, exhibited).

**Built on.** `CreditorPriority` (`total_paid`, `absolute_priority`,
`split_identity`, `junior_rationed`); Stage 1201 `ComputeLossIncidence`
(`Exhausts`, `equity_incidence_proportional`,
`fixed_claim_incidence_concentrated`, `incidence_not_elimination`);
`SolvencyByConstruction` (`default_iff`, `fixed_claims_exceed`,
`share_solvent`); `ShockIncidence` (`shortfall`, `defaults`,
`own_shortfall_zero`, `public_cost_pos_iff`); Stage 1149
`ComputeFirmBudgetPath` budget lines; Stage 1150
`ComputeReplacementPolicy.required`; `SupplierFee` (`fee_needs`,
`fee_exists`); `EquityDebt` (`equity_debt_optimal`, `debt_zero_unique`).

**Status: PARTIAL.** Priority consequences given the rule: one enterprise,
one date (statewise where stated), three legs. Rule choice and governance
of the order are Wave 9; enforcement and appeals are Wave 8; resolution of
the failed enterprise is Stage 1215. Fixed/senior claims appear only as
boundary comparisons showing what reintroducing them does, as in Stage
1201; no debt instrument or interest payment is introduced as a financing
leg.

**Not claimed.** That supplier seniority is welfare-superior in general
(continuity value against owner concentration is a supplied objective),
that the fee existence condition holds for any particular supplier, or
that the zero-fixed-claim optimum survives participation constraints
outside its stated conditions.
-/

namespace ComputeSupplierOwnerLossPriority

/-- The three operating legs competing for one date's receipts. The
priority order is supplied separately, as the ordering under which
payments are computed. -/
structure Waterfall where
  receipts : ℝ
  supplierDue : ℝ
  replacementDue : ℝ
  ownerDue : ℝ

/-- Operating due at a date, from Stage 1149's budget lines: non-labour
inputs, wages and maintenance. -/
def operatingDue (b : ComputeFirmBudgetPath.Budget) (t : ℕ) : ℝ :=
  b.inputCost t + b.wages t + b.maintenance t

/-- Supplier payment under supplier seniority. -/
def paySupplier (w : Waterfall) : ℝ := min w.supplierDue w.receipts

/-- Replacement payment after suppliers, before owners. -/
def payReplacement (w : Waterfall) : ℝ :=
  min w.replacementDue (max (w.receipts - w.supplierDue) 0)

/-- Owner payment last: the residual claim, capped at the owner due. -/
def payOwner (w : Waterfall) : ℝ :=
  min w.ownerDue (max (w.receipts - w.supplierDue - w.replacementDue) 0)

/-- Supplier payment when owners are senior (distributions first). -/
def paySupplierOwnerFirst (w : Waterfall) : ℝ :=
  min w.supplierDue (max (w.receipts - w.ownerDue) 0)

/-- Replacement payment when replacement is senior to everything. -/
def payReplacementFirst (w : Waterfall) : ℝ :=
  min w.replacementDue w.receipts

/-- Replacement payment when owners are senior. -/
def payReplacementOwnerFirst (w : Waterfall) : ℝ :=
  min w.replacementDue (max (w.receipts - w.ownerDue) 0)

/-- Statewise shortfall incidence of the three legs (0 suppliers,
1 replacement, 2 owners) under supplier seniority, for a receipts
process `R`. -/
def shortfallLeg (w : Waterfall) {S : Type*} (R : S → ℝ) :
    Fin 3 → S → ℝ :=
  fun k s => if k = 0 then w.supplierDue - min w.supplierDue (R s)
    else if k = 1 then w.replacementDue
      - min w.replacementDue (max (R s - w.supplierDue) 0)
    else w.ownerDue
      - min w.ownerDue (max (R s - w.supplierDue - w.replacementDue) 0)

/-- **Waterfall exhaustion.** Payments under the
supplier–replacement–owner order sum to the smaller of receipts and total
dues; the three shortfalls sum to the statewise shortfall
`max (total dues - receipts) 0`; and, statewise over a receipts process
`R`, the shortfall incidence across the three legs exhausts that
shortfall in Stage 1201's sense. The order assigns the loss; it does not
change its total. -/
theorem waterfall_exhausts (w : Waterfall)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue) :
    paySupplier w + payReplacement w + payOwner w
      = min w.receipts (w.supplierDue + w.replacementDue + w.ownerDue) ∧
    (w.supplierDue - paySupplier w) + (w.replacementDue - payReplacement w)
      + (w.ownerDue - payOwner w)
      = max (w.supplierDue + w.replacementDue + w.ownerDue - w.receipts) 0 ∧
    ∀ {S : Type*} [Fintype S] (R : S → ℝ),
      ComputeLossIncidence.Exhausts
        (fun s => max (w.supplierDue + w.replacementDue + w.ownerDue - R s) 0)
        (shortfallLeg w R) := by
  have hpay : paySupplier w + payReplacement w + payOwner w
      = min w.receipts (w.supplierDue + w.replacementDue + w.ownerDue) := by
    have h1 := CreditorPriority.total_paid (r := w.receipts)
      (Ps := w.supplierDue) (Pj := w.replacementDue) hr hs hp
    have h2 := CreditorPriority.total_paid (r := w.receipts)
      (Ps := w.supplierDue + w.replacementDue) (Pj := w.ownerDue)
      hr (by linarith) ho
    unfold paySupplier payReplacement payOwner
    rw [min_comm w.receipts (w.supplierDue + w.replacementDue)] at h1
    have hmax : max (w.receipts - w.supplierDue - w.replacementDue) 0
        = max (w.receipts - (w.supplierDue + w.replacementDue)) 0 := by
      ring_nf
    rw [hmax]
    linarith [h1, h2]
  refine ⟨hpay, ?_, ?_⟩
  · unfold paySupplier payReplacement payOwner
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · intro S _ R s
    unfold shortfallLeg
    rw [Fin.sum_univ_three]
    norm_num
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- **Absolute priority form.** If the replacement leg receives anything,
suppliers were paid in full (`CreditorPriority.absolute_priority`); if
owners receive anything, suppliers and replacement were both paid in
full. Below supplier dues, replacement and owners receive nothing: under
supplier seniority the owner residual is the first-loss piece, whole
suppliers and concentrated owner incidence until receipts fall below
dues. -/
theorem absolute_priority_form (w : Waterfall)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue) :
    (0 < payReplacement w → paySupplier w = w.supplierDue) ∧
    (0 < payOwner w → paySupplier w = w.supplierDue
      ∧ payReplacement w = w.replacementDue) ∧
    (w.receipts ≤ w.supplierDue → payReplacement w = 0 ∧ payOwner w = 0) := by
  have hgt : 0 < payOwner w →
      w.supplierDue + w.replacementDue < w.receipts := by
    intro h
    unfold payOwner at h
    have hpos : 0 < max (w.receipts - w.supplierDue - w.replacementDue) 0 :=
      lt_of_lt_of_le h (min_le_right _ _)
    by_contra hc
    push_neg at hc
    rw [max_eq_right (by linarith :
      w.receipts - w.supplierDue - w.replacementDue ≤ 0)] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · exact CreditorPriority.absolute_priority (r := w.receipts)
      (Ps := w.supplierDue) (Pj := w.replacementDue) h
  · have h2 := hgt h
    unfold paySupplier
    exact min_eq_left (by linarith)
  · have h2 := hgt h
    unfold payReplacement
    rw [min_eq_left (le_max_of_le_left (by linarith :
      w.replacementDue ≤ w.receipts - w.supplierDue))]
  · unfold payReplacement
    rw [max_eq_right (by linarith : w.receipts - w.supplierDue ≤ 0),
      min_eq_right hp]
  · unfold payOwner
    rw [max_eq_right (by linarith :
        w.receipts - w.supplierDue - w.replacementDue ≤ 0),
      min_eq_right ho]


/-- **Supplier seniority protects continuity.** In states where receipts
cover supplier dues but not supplier dues plus the owner claim,
supplier seniority pays operating claimants in full, while owner-first
leaves a positive operating shortfall: on Stage 1149's budget lines,
inputs, wages or maintenance go unpaid and next date's production is
unfunded. The price is the owner incidence concentration of
`absolute_priority_form`. -/
theorem supplier_seniority_continuity (w : Waterfall)
    (hspos : 0 < w.supplierDue)
    (hcover : w.supplierDue ≤ w.receipts)
    (hshort : w.receipts - w.ownerDue < w.supplierDue) :
    paySupplier w = w.supplierDue ∧
    paySupplierOwnerFirst w < w.supplierDue ∧
    0 < w.supplierDue - paySupplierOwnerFirst w := by
  have h1 : paySupplier w = w.supplierDue := min_eq_left hcover
  have h2 : paySupplierOwnerFirst w < w.supplierDue := by
    unfold paySupplierOwnerFirst
    rcases le_total (w.receipts - w.ownerDue) 0 with h | h
    · rw [max_eq_right h]
      by_cases hs : 0 < w.supplierDue
      · exact lt_of_le_of_lt (min_le_right _ _) hs
      · have : w.supplierDue ≤ 0 := le_of_not_gt hs
        rw [min_eq_left (by linarith)]
        linarith
    · rw [max_eq_left h]
      exact lt_of_le_of_lt (min_le_right _ _) hshort
  exact ⟨h1, h2, by linarith⟩

/-- **Replacement priority tradeoff.** Where receipts cover required
replacement (Stage 1150's `required`, in money terms as the replacement
due) but not replacement plus the owner claim, replacement seniority
funds replacement in full while distributions-first leaves a positive
replacement shortfall — capacity declines by the unfunded amount.
Distributions seniority liquidates capacity slowly while every date's
payout looks like income. -/
theorem replacement_priority_tradeoff (w : Waterfall)
    (hppos : 0 < w.replacementDue)
    (hcover : w.replacementDue ≤ w.receipts)
    (hshort : w.receipts - w.ownerDue < w.replacementDue) :
    payReplacementFirst w = w.replacementDue ∧
    payReplacementOwnerFirst w < w.replacementDue ∧
    0 < w.replacementDue - payReplacementOwnerFirst w := by
  have h1 : payReplacementFirst w = w.replacementDue := min_eq_left hcover
  have h2 : payReplacementOwnerFirst w < w.replacementDue := by
    unfold payReplacementOwnerFirst
    rcases le_total (w.receipts - w.ownerDue) 0 with h | h
    · rw [max_eq_right h]
      by_cases hp : 0 < w.replacementDue
      · exact lt_of_le_of_lt (min_le_right _ _) hp
      · have : w.replacementDue ≤ 0 := le_of_not_gt hp
        rw [min_eq_left (by linarith)]
        linarith
    · rw [max_eq_left h]
      exact lt_of_le_of_lt (min_le_right _ _) hshort
  exact ⟨h1, h2, by linarith⟩

/-- **The fee/share spectrum.** A break-even supplier fee — one at which
the supplier's expected log wealth equals the status quo — exists
exactly when full pass-through beats the status quo
(`SupplierFee.fee_exists`, `fee_needs`). At the poles: a pure fixed fee
`f` leaves a positive shortfall in any state with receipts below `f`,
while a pure share `share ≤ 1` of receipts has zero shortfall in every
state. Interior hybrids price the spectrum between Stage 1201's two
polar structures. -/
theorem fee_form {Sx : Type*} [Fintype Sx] {π n : Sx → ℝ} {W0 c : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) (hc : c < W0)
    (hc0 : 0 < c) (h1 : ∑ s, π s = 1) :
    ((∃ f ∈ Set.Icc (0 : ℝ) (∑ s, n s),
        SupplierFee.g π n W0 c f = Real.log W0)
      ↔ Real.log W0 ≤ ∑ s, π s * Real.log (W0 - c + n s)) ∧
    (∀ f r : ℝ, r < f → 0 < ShockIncidence.shortfall f r) ∧
    (∀ share r : ℝ, share ≤ 1 → 0 ≤ r →
      ShockIncidence.shortfall (share * r) r = 0) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    fun f r h => (ShockIncidence.shortfall_pos_iff f r).2 h,
    fun share r h1 hr =>
      ShockIncidence.own_shortfall_zero (α := share) (r := r) h1 hr⟩
  · obtain ⟨f, hf, hgf⟩ := h
    exact SupplierFee.fee_needs (π := π) (n := n) (W0 := W0) (c := c)
      hπ hn hc (Set.mem_Icc.mp hf).1 (le_of_eq hgf.symm)
  · exact SupplierFee.fee_exists (π := π) (n := n) (W0 := W0) (c := c)
      hn hc hc0 h1 h

/-- **Optimal priority boundary.** Under strict concavity (supergradient
form), homogeneity of marginal utility, positive prices and the stated
budget, any optimal mix of share claim `share` and fixed claim `b`
against the pure share claim `e` has `share = e` and `b = 0`
(`EquityDebt.debt_zero_unique`); weakly, no mix beats the pure share
claim (`equity_debt_optimal`). The interest-free structure is the
optimum of the stated problem. Its failure modes are the participation
and continuity constraints of `fee_form` and
`supplier_seniority_continuity`: where those bind, seniority is bought
with the default risk of the NEGATIVE below. -/
theorem optimal_priority_boundary {S : Type*} [Fintype S]
    (π Y : S → ℝ) (u m h : ℝ → ℝ) (e share b : ℝ)
    (hπ : ∀ s, 0 < π s) (hY : ∀ s, 0 < Y s) (he : 0 < e)
    (hsg : ∀ c d : ℝ, 0 < c → 0 < d → c ≠ d → u c < u d + m d * (c - d))
    (hhom : ∀ y : ℝ, 0 < y → m (e * y) = h e * m y) (hh : 0 ≤ h e)
    (hc : ∀ s, 0 < share * Y s + b)
    (hbud : share * (∑ s, π s * m (Y s) * Y s)
        + b * (∑ s, π s * m (Y s))
      ≤ e * (∑ s, π s * m (Y s) * Y s))
    (hopt : ∑ s, π s * u (e * Y s)
      ≤ ∑ s, π s * u (share * Y s + b))
    (s₁ s₂ : S) (hne : Y s₁ ≠ Y s₂) :
    share = e ∧ b = 0 ∧
    ∑ s, π s * u (share * Y s + b) ≤ ∑ s, π s * u (e * Y s) := by
  have hweak : ∀ c d : ℝ, 0 < c → 0 < d → u c ≤ u d + m d * (c - d) := by
    intro c d hc0 hd0
    by_cases hcd : c = d
    · rw [hcd, sub_self, mul_zero, add_zero]
    · exact (hsg c d hc0 hd0 hcd).le
  obtain ⟨hshare, hb⟩ := EquityDebt.debt_zero_unique (S := S) π Y u m h
    e share b hπ hY he hsg hhom hh hc hbud hopt s₁ s₂ hne
  exact ⟨hshare, hb, EquityDebt.equity_debt_optimal (S := S) π Y u m h
    e share b hπ hY he hweak hhom hh hc hbud⟩

/-- **Senior fixed claims reintroduce default (NEGATIVE).** A senior
fixed due `D` above receipts in state `s` creates a default state:
positive shortfall, `s` in the default set, and some claimant unpaid
under any feasible payment (`fixed_claims_exceed`); the concentrated
incidence form is Stage 1201's. Pure share claims have no such state:
shortfall zero at every receipts level, and a positive share of positive
receipts is positive (`share_solvent`). Seniority buys supplier
protection with default risk. -/
theorem senior_fixed_claim_reintroduces_default {S ι : Type*}
    [Fintype S] [Fintype ι] (D : ℝ) (R : S → ℝ) (s : S) (hD : R s < D)
    (b : ι → ℝ) (hB : R s < ∑ i, b i) (pay : ι → ℝ)
    (hfeas : ∑ i, pay i ≤ R s) :
    0 < ShockIncidence.shortfall D (R s) ∧
    s ∈ ShockIncidence.defaults D R ∧
    (∃ i, pay i < b i) ∧
    (∀ share : ℝ, share ≤ 1 → 0 ≤ R s →
      ShockIncidence.shortfall (share * R s) (R s) = 0) ∧
    (∀ share : ℝ, 0 < share → (∀ t, 0 < R t) → 0 < share * R s) := by
  refine ⟨(ShockIncidence.shortfall_pos_iff D (R s)).2 hD, ?_,
    SolvencyByConstruction.fixed_claims_exceed (S := S) (I := ι) R b s hB
      pay hfeas,
    fun share h1 hr =>
      ShockIncidence.own_shortfall_zero (α := share) (r := R s) h1 hr,
    fun share hshare hR =>
      SolvencyByConstruction.share_solvent (S := S) R share hR hshare s⟩
  simp only [ShockIncidence.defaults, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact hD

/-- **Priority does not eliminate loss (NEGATIVE).** Supplier-first and
owner-first waterfalls leave the same total shortfall; when receipts
fall below total dues, no ordering pays everyone in full, and any
incidence structure exhausting the statewise shortfall has total
incidence exactly the shortfall in every state — a claim to protect
everyone in the bad state violates exhaustion (Stage 1201
`incidence_not_elimination`, exhibited on the waterfall incidence). -/
theorem priority_not_elimination (w : Waterfall)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue)
    (hshort : w.receipts
      < w.supplierDue + w.replacementDue + w.ownerDue) :
    ¬ (paySupplier w = w.supplierDue
      ∧ payReplacement w = w.replacementDue
      ∧ payOwner w = w.ownerDue) ∧
    (w.supplierDue - paySupplier w) + (w.replacementDue - payReplacement w)
      + (w.ownerDue - payOwner w)
      = w.supplierDue + w.replacementDue + w.ownerDue - w.receipts ∧
    ∀ {S : Type*} [Fintype S] (R : S → ℝ) (s : S),
      ¬ (∑ k : Fin 3, shortfallLeg w R k s
        < max (w.supplierDue + w.replacementDue + w.ownerDue - R s) 0) := by
  have hex := waterfall_exhausts w hr hs hp ho
  refine ⟨fun h => ?_, ?_, fun {S} _ R s => ?_⟩
  · rw [h.1, h.2.1, h.2.2] at hex
    have := hex.1
    rw [min_eq_left hshort.le] at this
    linarith
  · rw [hex.2.1, max_eq_left (by linarith)]
  · have hne := ComputeLossIncidence.incidence_not_elimination
      (S := S) (κ := Fin 3) (ι := Fin 1)
      (fun s => max (w.supplierDue + w.replacementDue + w.ownerDue - R s) 0)
      (shortfallLeg w R)
      (hex.2.2 R)
      (fun _ _ => 0) (fun _ _ => 0) (fun t => by simp)
    exact hne.1 s

#print axioms ComputeSupplierOwnerLossPriority.Waterfall
#print axioms ComputeSupplierOwnerLossPriority.operatingDue
#print axioms ComputeSupplierOwnerLossPriority.paySupplier
#print axioms ComputeSupplierOwnerLossPriority.payReplacement
#print axioms ComputeSupplierOwnerLossPriority.payOwner
#print axioms ComputeSupplierOwnerLossPriority.paySupplierOwnerFirst
#print axioms ComputeSupplierOwnerLossPriority.payReplacementFirst
#print axioms ComputeSupplierOwnerLossPriority.payReplacementOwnerFirst
#print axioms ComputeSupplierOwnerLossPriority.shortfallLeg
#print axioms ComputeSupplierOwnerLossPriority.waterfall_exhausts
#print axioms ComputeSupplierOwnerLossPriority.absolute_priority_form
#print axioms ComputeSupplierOwnerLossPriority.supplier_seniority_continuity
#print axioms ComputeSupplierOwnerLossPriority.replacement_priority_tradeoff
#print axioms ComputeSupplierOwnerLossPriority.fee_form
#print axioms ComputeSupplierOwnerLossPriority.optimal_priority_boundary
#print axioms ComputeSupplierOwnerLossPriority.senior_fixed_claim_reintroduces_default
#print axioms ComputeSupplierOwnerLossPriority.priority_not_elimination

end ComputeSupplierOwnerLossPriority
