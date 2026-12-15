/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscPrimitives
import ShockIncidence
import ComputeLossIncidence
import ShapeInterest
import PriceOfTimeAndRiba
import ComputeSupplierOwnerLossPriority

/-!
# Debt contract primitive (Stage 1291)

Milestone 8 compares one restricted economy in two regimes:
interest-bearing debt banned (R0) and allowed (R1). This stage
adds debt as a new contract type, not a new economy. A
`DebtContract` names a borrower, a lender, a principal `P`, a
gross rate `Rd`, a maturity date and a seniority leg; the face
is `F = Rd * P` and the premium is `F - P`, the shape/premium
separation of Stage 350. On borrower receipts `R` the lender is
paid `debtPayoff F R = min F R` (limited liability), the
borrower keeps the residual `max (R - F) 0`, and default is
`R < F`. The payoff shape is defined once here for the
milestone, with agreement lemmas to the Stage 807 and Stage
1201 forms rather than a sixth copy of `min (y, D)`.

**Results.** Payoff plus residual exhaust receipts
(`debt_split_agree`, Stage 807 `debt_split`); default holds
exactly when the residual is zero and the shortfall positive
(`default_iff`, Stage 807 `shortfall_pos_iff`), equivalently
when the payoff falls below face (`default_iff_payoff_lt`);
the face decomposes as principal plus premium, positive exactly
when `Rd > 1` at positive principal (`premium_pos`); what the
lender gains from a premium is at most what the borrower loses
(`premium_gain_le_loss`, Stage 350 `lender_gain_le_loss`
transported); debt sits in the Stage 1214 waterfall as a fourth
due, after suppliers and replacement, before owners, and the
extended waterfall still exhausts (`waterfall_debt_exhausts`);
an equal-expected-value ownership share exists for comparison
(`debt_equal_value_equity`, Stage 807 `equal_value`).

**The Stage 856 gap, closed explicitly.** `IsRiba q pay`
(Stage 856) is a fixed payout strictly above price across
*every* revenue profile. The no-default fixed payout `F` is
`IsRiba` at price `P < F` (`fixed_payout_is_riba`), but the
limited-liability payoff `min F R` is not: it falls below face
exactly on default states (`payoff_below_face_iff_default`,
`ll_payoff_not_riba`). "Interest-bearing" in this milestone
therefore means premium `> 0` with the limited-liability
payoff, named as such; it is not the Stage 856 fixed-payout
object once default states exist.

**ESC link and the amount gap.** Stage 1060 contracts carry
`amount : ℕ`. Debt face and payoff are real, so this stage
states an ℝ-amount extension (`ContractR`, `ObligationR`,
`settleR`) beside ESC, with an agreement lemma to
`EscPrimitives.Contract` and `EscPrimitives.settle` when the
amount is a natural number (`contractR_agrees`,
`settleR_agrees`). Nothing is silently coerced. The debt
contract's trigger is its maturity/settlement date; the
obligation amount at receipts `R` is `debtPayoff F R`
(`debt_obligation`).

**NEGATIVE.** `lender_bears_no_production_risk`: with `Rd > 1`
and no default in any state, the lender payoff is the constant
face, independent of receipts, while every unit of receipts
variation lands on the residual. `premium_without_risk`: the
premium is positive while lender state-contingency is zero.
The equal-value equity share of Stage 807, by contrast, bears
proportional risk at the same expected payment.

**Built on.** Stage 1060 `EscPrimitives` (contract, obligation,
settlement), Stage 807 `ShockIncidence` (`debt_split`,
`shortfall_pos_iff`, `equal_value`, `defaults`), Stage 1201
`ComputeLossIncidence` (fixed-claim incidence form), Stage 350
`ShapeInterest` (premium separation, `lender_gain_le_loss`),
Stage 856 `PriceOfTimeAndRiba` (`IsRiba`), Stage 1214
`ComputeSupplierOwnerLossPriority` (`Waterfall`, payments).

**Status: PARTIAL.** The payoff-shape lemmas are proved as
stated. Contract terms are supplied; payoff, default and
incidence are derived. There is no market and no rate
formation yet: `Rd` is a parameter until Stage 1292. No
equilibrium, collateral, cascade or welfare claim is made here.

**Not claimed.** That debt is optimal or suboptimal for either
party (Stages 327/354 record regimes where it is), that the
quoted rate clears, or that seniority placement is
welfare-superior. Maturity is a date field only; rollover,
convertibility and equity wipeout beyond the waterfall are
excluded toggles.
-/

namespace DebtContractPrimitive

/-- A debt contract: borrower, lender, principal, gross rate,
maturity date, and seniority leg (`0` suppliers, `1`
replacement, `2` debt, `3` owners in the extended Stage 1214
waterfall). Terms are supplied; nothing here clears a market. -/
structure DebtContract (P : Type*) where
  borrower : P
  lender : P
  principal : ℝ
  grossRate : ℝ
  maturity : ℕ
  seniority : Fin 4

/-- Face value: gross rate times principal. -/
def face {P : Type*} (c : DebtContract P) : ℝ :=
  c.grossRate * c.principal

/-- Premium: face less principal (Stage 350 separation of the
debt shape from the interest on it). -/
def premium {P : Type*} (c : DebtContract P) : ℝ :=
  face c - c.principal

/-- Limited-liability lender payoff on borrower receipts `R`. -/
def debtPayoff (F R : ℝ) : ℝ := min F R

/-- Borrower residual after the debt claim. -/
def residual (F R : ℝ) : ℝ := max (R - F) 0

/-- Default: receipts fall below face. -/
def DebtDefault (F R : ℝ) : Prop := R < F

/-- Payoff plus residual exhaust receipts: agreement with
Stage 807 `ShockIncidence.debt_split`. -/
theorem debt_split_agree (F R : ℝ) :
    debtPayoff F R + residual F R = R := by
  exact ShockIncidence.debt_split F R

/-- Default exactly when the residual is zero and the
shortfall (Stage 807 form) is positive. -/
theorem default_iff (F R : ℝ) :
    DebtDefault F R ↔
      residual F R = 0 ∧ 0 < ShockIncidence.shortfall F R := by
  rw [ShockIncidence.shortfall_pos_iff]
  unfold DebtDefault residual
  constructor
  · intro h
    exact ⟨max_eq_right (by linarith), h⟩
  · intro h
    exact h.2

/-- Default exactly when the limited-liability payoff falls
below face. -/
theorem default_iff_payoff_lt (F R : ℝ) :
    DebtDefault F R ↔ debtPayoff F R < F := by
  unfold DebtDefault debtPayoff
  constructor
  · intro h
    rw [min_eq_right h.le]
    exact h
  · intro h
    by_contra hc
    rw [not_lt] at hc
    rw [min_eq_left hc] at h
    exact lt_irrefl _ h

/-- The payoff equals face exactly off the default states. -/
theorem payoff_eq_face_iff_not_default (F R : ℝ) :
    debtPayoff F R = F ↔ ¬ DebtDefault F R := by
  unfold DebtDefault debtPayoff
  constructor
  · intro h hc
    rw [min_eq_right hc.le] at h
    linarith
  · intro h
    rw [not_lt] at h
    exact min_eq_left h

/-- Face is principal plus premium, and the premium is
positive exactly in the interest-bearing case `Rd > 1` at
positive principal. -/
theorem premium_pos {P : Type*} (c : DebtContract P)
    (hP : 0 < c.principal) :
    face c = c.principal + premium c ∧
      (0 < premium c ↔ 1 < c.grossRate) := by
  unfold premium face
  constructor
  · ring
  · constructor
    · intro h
      by_contra hc
      rw [not_lt] at hc
      have : c.grossRate * c.principal ≤ c.principal := by
        have h := mul_le_mul_of_nonneg_right hc hP.le
        simpa using h
      linarith
    · intro h
      have : c.principal < c.grossRate * c.principal := by
        have h' := mul_lt_mul_of_pos_right h hP
        simpa using h'
      linarith

/-- What the lender gains from a premium is at most what the
borrower loses: Stage 350 `lender_gain_le_loss` transported
to this stage's contract shape. -/
theorem premium_gain_le_loss {S : Type*} [Fintype S]
    {π y : S → ℝ} (hπ : ∀ s, 0 ≤ π s) {c : ℝ} (hc : 0 ≤ c)
    {D0 D : ℝ} (h : D0 ≤ D) :
    ShapeInterest.lender π y c D - ShapeInterest.lender π y c D0 ≤
      ShapeInterest.resid π y D0 - ShapeInterest.resid π y D :=
  ShapeInterest.lender_gain_le_loss (π := π) (y := y) hπ hc h

/-- Equal-expected-value ownership share for comparison:
Stage 807 `equal_value` at this stage's face. -/
theorem debt_equal_value_equity {S : Type*} [Fintype S]
    {π R : S → ℝ} {F : ℝ} (hπ : ∀ s, 0 ≤ π s)
    (hR : ∀ s, 0 ≤ R s) (hF : 0 ≤ F)
    (hE : 0 < ShockIncidence.E π R) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧
      α * ShockIncidence.E π R =
        ShockIncidence.E π (fun s => debtPayoff F (R s)) := by
  obtain ⟨α, hα0, hα1, hα⟩ :=
    ShockIncidence.equal_value (π := π) (R := R) (D := F) hπ hR hF hE
  exact ⟨α, hα0, hα1, hα⟩

/-- Default states agree with Stage 807 `defaults` and with
the Stage 1201 fixed-claim shortfall leg. -/
theorem default_states_agree {S : Type*} [Fintype S]
    (F : ℝ) (R : S → ℝ) (s : S) :
    (DebtDefault F (R s) ↔ s ∈ ShockIncidence.defaults F R) ∧
      ShockIncidence.shortfall F (R s) =
        max (F - R s) 0 := by
  constructor
  · simp [DebtDefault, ShockIncidence.defaults]
  · rfl

/-- The no-default fixed payout is a Stage 856 `IsRiba`
contract at any price below face. -/
theorem fixed_payout_is_riba {P F : ℝ} (h : P < F) :
    PriceOfTimeAndRiba.IsRiba (D := Fin 1) P (fun _ => F) :=
  ⟨F, h, fun _ => rfl⟩

/-- The limited-liability payoff falls below face exactly on
default states, so it is not the Stage 856 fixed payout. -/
theorem payoff_below_face_iff_default (F R : ℝ) :
    debtPayoff F R < F ↔ DebtDefault F R :=
  (default_iff_payoff_lt F R).symm

/-- The limited-liability payoff claim is not `IsRiba`: its
payout varies with realised receipts once default states
exist. "Interest-bearing" here is premium `> 0` with this
payoff, not a fixed payout across every profile. -/
theorem ll_payoff_not_riba {P F : ℝ} (hF : 0 < F) :
    ¬ PriceOfTimeAndRiba.IsRiba (D := Fin 1) P
      (fun X : Fin 1 → ℝ => debtPayoff F (X 0)) := by
  rintro ⟨G, -, hconst⟩
  have h0 := hconst (fun _ => 0)
  have h1 := hconst (fun _ => F + 1)
  have h0' : min F 0 = G := h0
  have h1' : min F (F + 1) = G := h1
  rw [min_eq_right hF.le] at h0'
  rw [min_eq_left (by linarith : F ≤ F + 1)] at h1'
  linarith

/-! ### The ℝ-amount ESC extension

Stage 1060 amounts are natural numbers. Debt amounts are real,
so the extension lives beside ESC with agreement lemmas. -/

/-- ℝ-amount contract, beside Stage 1060 `Contract`. -/
structure ContractR (P K : Type*) where
  payer : P
  payee : P
  trigger : K
  amount : ℝ

/-- ℝ-amount obligation, beside Stage 1060 `Obligation`. -/
structure ObligationR (P : Type*) where
  payer : P
  payee : P
  amount : ℝ
  source : ℕ

/-- ℝ-amount settlement, beside Stage 1060 `Settlement`. -/
structure SettlementR (P : Type*) where
  payer : P
  payee : P
  amount : ℝ
  source : ℕ

/-- Settling an ℝ-amount obligation. -/
def settleR {P : Type*} (o : ObligationR P) : SettlementR P :=
  ⟨o.payer, o.payee, o.amount, o.source⟩

/-- Agreement with Stage 1060: an ℝ-amount contract whose
amount is a natural number is a Stage 1060 contract with the
same parties, trigger and amount. -/
theorem contractR_agrees {P K : Type*} (c : ContractR P K)
    (n : ℕ) (h : c.amount = n) :
    ∃ c' : EscPrimitives.Contract P K,
      c'.payer = c.payer ∧ c'.payee = c.payee ∧
        c'.trigger = c.trigger ∧ (c'.amount : ℝ) = c.amount :=
  ⟨⟨c.payer, c.payee, c.trigger, n⟩, rfl, rfl, rfl, by rw [h]⟩

/-- Agreement of settlement: at a natural amount, `settleR`
and Stage 1060 `settle` pay the same amount between the same
parties from the same source. -/
theorem settleR_agrees {P : Type*} (o : ObligationR P)
    (n : ℕ) (h : o.amount = n) :
    (settleR o).payer = o.payer ∧ (settleR o).payee = o.payee ∧
      (settleR o).amount = (EscPrimitives.settle
        ⟨o.payer, o.payee, n, o.source⟩).amount ∧
      (settleR o).source = o.source :=
  ⟨rfl, rfl, by simp [settleR, EscPrimitives.settle, h], rfl⟩

/-- The debt obligation at receipts `R`: borrower pays lender
the limited-liability payoff, sourced at the maturity date. -/
def debtObligation {P : Type*} (c : DebtContract P) (R : ℝ) :
    ObligationR P :=
  ⟨c.borrower, c.lender, debtPayoff (face c) R, c.maturity⟩

/-- The debt obligation's amount is the payoff, between the
contract's parties, at the maturity date. -/
theorem debt_obligation {P : Type*} (c : DebtContract P) (R : ℝ) :
    (debtObligation c R).payer = c.borrower ∧
      (debtObligation c R).payee = c.lender ∧
      (debtObligation c R).amount = debtPayoff (face c) R ∧
      (debtObligation c R).source = c.maturity :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Seniority: debt as a fourth waterfall due -/

/-- Debt payment in the extended Stage 1214 waterfall: after
suppliers and replacement, before owners. -/
def payDebt (w : ComputeSupplierOwnerLossPriority.Waterfall)
    (F : ℝ) : ℝ :=
  min F (max (w.receipts - w.supplierDue - w.replacementDue) 0)

/-- Owner payment after the debt leg. -/
def payOwnerAfterDebt
    (w : ComputeSupplierOwnerLossPriority.Waterfall) (F : ℝ) : ℝ :=
  min w.ownerDue
    (max (max (w.receipts - w.supplierDue - w.replacementDue) 0
      - F) 0)

/-- **Extended waterfall exhaustion.** Supplier, replacement,
debt and owner payments sum to the smaller of receipts and
total dues. Seniority assigns the loss; it does not change
its total (Stage 1214 `waterfall_exhausts`, extended). -/
theorem waterfall_debt_exhausts
    (w : ComputeSupplierOwnerLossPriority.Waterfall) (F : ℝ)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (hF : 0 ≤ F)
    (ho : 0 ≤ w.ownerDue) :
    ComputeSupplierOwnerLossPriority.paySupplier w +
        ComputeSupplierOwnerLossPriority.payReplacement w +
        payDebt w F + payOwnerAfterDebt w F =
      min w.receipts
        (w.supplierDue + w.replacementDue + F + w.ownerDue) := by
  have h1 := CreditorPriority.total_paid (r := w.receipts)
    (Ps := w.supplierDue) (Pj := w.replacementDue) hr hs hp
  have h2 := CreditorPriority.total_paid
    (r := max (w.receipts - w.supplierDue - w.replacementDue) 0)
    (Ps := F) (Pj := w.ownerDue) (le_max_right _ _) hF ho
  have h3 := CreditorPriority.total_paid (r := w.receipts)
    (Ps := w.supplierDue + w.replacementDue)
    (Pj := F + w.ownerDue) hr (by linarith) (by linarith)
  unfold ComputeSupplierOwnerLossPriority.paySupplier
    ComputeSupplierOwnerLossPriority.payReplacement
    payDebt payOwnerAfterDebt
  rw [min_comm (max (w.receipts - w.supplierDue
    - w.replacementDue) 0) (F + w.ownerDue)] at h2
  rw [min_comm (w.supplierDue + w.replacementDue) w.receipts,
    show w.receipts - (w.supplierDue + w.replacementDue)
      = w.receipts - w.supplierDue - w.replacementDue by ring] at h3
  rw [show w.supplierDue + w.replacementDue + F + w.ownerDue
    = (w.supplierDue + w.replacementDue) + (F + w.ownerDue) by ring]
  linarith [h1, h2, h3]

/-- Stage 1201 fixed-claim incidence at this stage's face:
the lender leg's incidence is exactly the Stage 807 shortfall. -/
theorem fixed_claim_incidence_leg {S : Type*} [Fintype S]
    (F E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) (s : S) :
    ComputeLossIncidence.cappedIncidence E
        (fun s => max ((F + E) - R s) 0) 1 s =
      ShockIncidence.shortfall F (R s) :=
  (ComputeLossIncidence.fixed_claim_incidence_concentrated
    F E hE R).2.1 s

/-! ### NEGATIVE: no production risk without default -/

/-- **NEGATIVE: the lender bears no production risk when
there is no default.** At gross rate above one with receipts
covering face in every state, the lender payoff is the
constant face, independent of receipts, and every unit of
receipts variation lands on the borrower's residual. -/
theorem lender_bears_no_production_risk {P S : Type*}
    (c : DebtContract P) (hP : 0 < c.principal)
    (hRd : 1 < c.grossRate) (R : S → ℝ)
    (hnd : ∀ s, ¬ DebtDefault (face c) (R s)) :
    (∀ s, debtPayoff (face c) (R s) = face c) ∧
      (∀ s t, residual (face c) (R s) - residual (face c) (R t)
        = R s - R t) ∧
      0 < premium c := by
  have hge : ∀ s, face c ≤ R s := by
    intro s
    have := hnd s
    unfold DebtDefault at this
    linarith [not_lt.1 this]
  refine ⟨fun s => min_eq_left (hge s), fun s t => ?_,
    ((premium_pos c hP).2).2 hRd⟩
  unfold residual
  rw [max_eq_left (by linarith [hge s]),
    max_eq_left (by linarith [hge t])]
  ring

/-- **NEGATIVE companion: premium without risk.** The premium
is positive while lender state-contingency is zero: the
payoff does not vary across any two no-default states. The
equal-value equity share (Stage 807) bears proportional risk
at the same expected payment; the debt claim, off default,
bears none. -/
theorem premium_without_risk {P : Type*} (c : DebtContract P)
    (hP : 0 < c.principal) (hRd : 1 < c.grossRate)
    {R R' : ℝ} (hR : face c ≤ R) (hR' : face c ≤ R') :
    0 < premium c ∧ debtPayoff (face c) R = debtPayoff (face c) R' ∧
      residual (face c) R - residual (face c) R' = R - R' := by
  refine ⟨((premium_pos c hP).2).2 hRd, ?_, ?_⟩
  · unfold debtPayoff
    rw [min_eq_left hR, min_eq_left hR']
  · unfold residual
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/-! ### Non-vacuity witness -/

/-- Witness contract: principal `1`, gross rate `3 / 2`, face
`3 / 2`, maturity date `1`, debt seniority leg. -/
noncomputable def witnessContract : DebtContract (Fin 2) where
  borrower := 0
  lender := 1
  principal := 1
  grossRate := 3 / 2
  maturity := 1
  seniority := 2

/-- **Non-vacuity witness.** At the witness contract, receipts
`1` default (payoff `1`, residual `0`) and receipts `2` do not
(payoff `3 / 2`, residual `1 / 2`); the no-default receipts
`2` and `3` pay the constant face with premium `1 / 2`, the
NEGATIVE's hypotheses and conclusion at computed numbers; the
extended waterfall at receipts `4` with supplier, replacement
and owner dues `1` each pays every leg in full. -/
theorem debt_contract_witness :
    face witnessContract = 3 / 2 ∧ premium witnessContract = 1 / 2 ∧
      DebtDefault (face witnessContract) 1 ∧
      debtPayoff (face witnessContract) 1 = 1 ∧
      residual (face witnessContract) 1 = 0 ∧
      ¬ DebtDefault (face witnessContract) 2 ∧
      debtPayoff (face witnessContract) 2 = 3 / 2 ∧
      residual (face witnessContract) 2 = 1 / 2 ∧
      debtPayoff (face witnessContract) 3 = 3 / 2 ∧
      residual (face witnessContract) 3 = 3 / 2 ∧
      (∀ s : Fin 2, debtPayoff (face witnessContract)
        (![2, 3] s) = face witnessContract) := by
  have hface : face witnessContract = 3 / 2 := by
    show (3 : ℝ) / 2 * 1 = 3 / 2
    norm_num
  refine ⟨hface, by unfold premium; rw [hface]; show (3 : ℝ) / 2 - 1 = 1 / 2; norm_num,
    by unfold DebtDefault; rw [hface]; norm_num,
    by unfold debtPayoff; rw [hface]; norm_num,
    by unfold residual; rw [hface]; norm_num,
    by unfold DebtDefault; rw [hface]; norm_num,
    by unfold debtPayoff; rw [hface]; norm_num,
    by unfold residual; rw [hface]; norm_num,
    by unfold debtPayoff; rw [hface]; norm_num,
    by unfold residual; rw [hface]; norm_num,
    fun s => ?_⟩
  fin_cases s <;> simp [debtPayoff, hface] <;> norm_num

#print axioms DebtContractPrimitive.debt_split_agree
#print axioms DebtContractPrimitive.default_iff
#print axioms DebtContractPrimitive.default_iff_payoff_lt
#print axioms DebtContractPrimitive.payoff_eq_face_iff_not_default
#print axioms DebtContractPrimitive.premium_pos
#print axioms DebtContractPrimitive.premium_gain_le_loss
#print axioms DebtContractPrimitive.debt_equal_value_equity
#print axioms DebtContractPrimitive.default_states_agree
#print axioms DebtContractPrimitive.fixed_payout_is_riba
#print axioms DebtContractPrimitive.payoff_below_face_iff_default
#print axioms DebtContractPrimitive.ll_payoff_not_riba
#print axioms DebtContractPrimitive.contractR_agrees
#print axioms DebtContractPrimitive.settleR_agrees
#print axioms DebtContractPrimitive.debt_obligation
#print axioms DebtContractPrimitive.waterfall_debt_exhausts
#print axioms DebtContractPrimitive.fixed_claim_incidence_leg
#print axioms DebtContractPrimitive.lender_bears_no_production_risk
#print axioms DebtContractPrimitive.premium_without_risk
#print axioms DebtContractPrimitive.debt_contract_witness
#print axioms DebtContractPrimitive.DebtContract
#print axioms DebtContractPrimitive.face
#print axioms DebtContractPrimitive.premium
#print axioms DebtContractPrimitive.debtPayoff
#print axioms DebtContractPrimitive.residual
#print axioms DebtContractPrimitive.DebtDefault
#print axioms DebtContractPrimitive.ContractR
#print axioms DebtContractPrimitive.ObligationR
#print axioms DebtContractPrimitive.SettlementR
#print axioms DebtContractPrimitive.settleR
#print axioms DebtContractPrimitive.debtObligation
#print axioms DebtContractPrimitive.payDebt
#print axioms DebtContractPrimitive.payOwnerAfterDebt
#print axioms DebtContractPrimitive.witnessContract

end DebtContractPrimitive
