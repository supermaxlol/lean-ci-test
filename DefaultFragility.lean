/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtContractPrimitive
import DebtCascade
import ComputeEnterpriseResolution
import ViabilityForever

/-!
# Default and fragility (Stage 1298)

Milestone 8 compares one restricted economy with
interest-bearing debt banned (R0) and allowed (R1). This stage
states the fragility difference. R1 adds a failure mode R0 does
not have: default at one link shortens the payment into the
next link, and where downstream slack is smaller than the
upstream shortfall the default passes down the chain. R0 has
no default state — an ownership claim pays at most receipts by
construction — but R0 is not safe either: rent below upkeep
still kills viability at a finite date. Neither regime is
"safe"; the failure modes differ, and that is the comparison
proved here.

The cascade object is an overlay, supplied, not derived from
the Stage 1256 economy: that economy has one aggregate sector
and no link matrix, so it does not cascade by itself. A
`DebtChain` supplies faces `faces k` owed by enterprise `k`
to enterprise `k + 1` and own receipts `receipts k`; payments
are Stage 809's chain payments `DebtCascade.pD`, reused, not
redefined. Default at link `k` is receipts plus the payment
received from upstream falling below face, which is Stage
1291's `DebtDefault` at that face.

**Results.** A shock at link `0` triggers default there
exactly when its size exceeds the threshold
`receipts 0 - faces 0` (`shock_default_iff`), and weakly
lowers every payment downstream (`shock_lowers_payments`,
Stage 809 `debt_mono`). Default passes to the next link
exactly when downstream slack is below the upstream shortfall
(`cascade_step_iff`, Stage 809 `contagion_iff` transported to
the overlay); a defaulting link pays the next strictly less
than face (`default_passes_overlay`, Stage 809
`default_passes`); with no slack anywhere, default at one
link is default at every later link (`defaults_all_from`).
Settlement propagation is the Stage 1291 obligation: the
amount settled on link `k`'s contract is exactly the payment
into link `k + 1` (`settlement_amount_eq_payment_succ`), and
default at `k` holds exactly when that settled amount falls
below face (`defaultsAt_iff_settlement_short`), so the
shortfall is an obligation shortfall in the settlement layer,
not a side statistic. In R0, ownership payments never exceed
receipts at any link (`r0_no_default`, Stage 809
`own_never_defaults`) and losses still travel downstream as
smaller receipts (`r0_loss_travels`, Stage 809 `own_mono`).

**NEGATIVE.** `no_default_not_no_failure`: R0 has no default
state and still fails — the Stage 1275 shocked budget (rent
collapsing below upkeep) is not viable at some finite date,
and the Stage 1139 upkeep kernel is empty after the shock
(Stage 1275 `shock_kernel_empty`). `cascade_needs_links`:
default at a link does not by itself imply downstream
default; with enough downstream slack the next link pays in
full. The cascade is a property of the supplied link network
and its slacks, not of debt alone, and no cascade is claimed
for the single-sector Stage 1256 economy.

**Built on.** Stage 1291 `DebtContractPrimitive` (contract,
face, payoff, obligation), Stage 809 `DebtCascade` (chain
payments, `contagion_iff`, `default_passes`,
`own_never_defaults`, `debt_mono`, `own_mono`), Stage 1215
`ComputeEnterpriseResolution` (`contagion_form`, cited in the
witness), Stage 1275 `ViabilityForever` (viable-forever
witness, shocked budget, `shock_kernel_empty`), and through
it Stage 1139 `OWRVUpkeepBridge` (rent against upkeep) and
Stage 1246 `ComputeEquilibriumViability`. Stage 1211's
capital-call stack is the neighbouring liquidity failure
mode; it is not joined here, since default in this stage is
a settlement shortfall, not a call on owners.

**Status: PARTIAL**, principal NEGATIVE. The network, faces
and receipts are supplied; the threshold, the cascade
condition and the settlement shortfall are derived. The
chain is one-directional with no cycles of claims (cyclic
clearing is not proved here, as in Stage 809), default
carries no extra deadweight cost, and no equilibrium,
collateral or welfare claim is made.

**Not claimed.** That the Stage 1256/1270 economy cascades
(it has no links to cascade through), that R0 is safer
overall (its viability failure mode is exhibited, not
ranked), that default is costless beyond the shortfall, or
that the threshold computed here is a market quantity: faces
and receipts are supplied until the regime stages price them.
-/

namespace DefaultFragility

/-- A supplied chain of debt links: enterprise `k` owes face
`faces k` to enterprise `k + 1` and has own receipts
`receipts k`. The network is supplied; Stage 1256 has one
aggregate sector and no such overlay. -/
structure DebtChain where
  faces : ℕ → ℝ
  receipts : ℕ → ℝ

#print axioms DefaultFragility.DebtChain

/-- Payments along the chain: Stage 809's `DebtCascade.pD`.
`payment c k` is what enterprise `k` receives from upstream;
`payment c (k + 1)` is what it pays on. -/
def payment (c : DebtChain) (k : ℕ) : ℝ :=
  DebtCascade.pD c.receipts c.faces k

#print axioms DefaultFragility.payment

/-- Default at link `k`: own receipts plus the payment
received from upstream fall below face. This is Stage 1291's
`DebtDefault` at face `faces k`. -/
def defaultsAt (c : DebtChain) (k : ℕ) : Prop :=
  c.receipts k + payment c k < c.faces k

#print axioms DefaultFragility.defaultsAt

/-- The shortfall at link `k`: face less receipts and the
upstream payment. Positive exactly on default. -/
def shortfall (c : DebtChain) (k : ℕ) : ℝ :=
  c.faces k - (c.receipts k + payment c k)

#print axioms DefaultFragility.shortfall

/-- Downstream slack at link `k`: what enterprise `k + 1`
could absorb, its own receipts plus the full upstream face,
less its own face. The cascade condition compares this with
the upstream shortfall. -/
def slack (c : DebtChain) (k : ℕ) : ℝ :=
  c.receipts (k + 1) + c.faces k - c.faces (k + 1)

#print axioms DefaultFragility.slack

/-- Default at a link exactly when its shortfall is
positive. -/
theorem defaultsAt_iff_shortfall_pos (c : DebtChain) (k : ℕ) :
    defaultsAt c k ↔ 0 < shortfall c k := by
  unfold defaultsAt shortfall
  constructor <;> intro h <;> linarith

#print axioms DefaultFragility.defaultsAt_iff_shortfall_pos

/-! ### Settlement propagation (Stage 1291 contract) -/

/-- Link `k` as a Stage 1291 debt contract between
enterprises `k` and `k + 1`, gross rate `3 / 2`, principal
chosen so the face is `faces k`. -/
noncomputable def contractAt (c : DebtChain) (k : ℕ) :
    DebtContractPrimitive.DebtContract ℕ where
  borrower := k
  lender := k + 1
  principal := c.faces k / (3 / 2)
  grossRate := 3 / 2
  maturity := 0
  seniority := 2

#print axioms DefaultFragility.contractAt

/-- The link contract's face is the chain face. -/
theorem face_contractAt (c : DebtChain) (k : ℕ) :
    DebtContractPrimitive.face (contractAt c k) = c.faces k := by
  unfold DebtContractPrimitive.face contractAt
  ring

#print axioms DefaultFragility.face_contractAt

/-- The amount settled on link `k`'s contract at its
receipts: the Stage 1291 obligation amount. -/
noncomputable def settlementAmount (c : DebtChain) (k : ℕ) : ℝ :=
  (DebtContractPrimitive.debtObligation (contractAt c k)
    (c.receipts k + payment c k)).amount

#print axioms DefaultFragility.settlementAmount

/-- The settled amount is the Stage 1291 limited-liability
payoff at the chain face. -/
theorem settlement_amount_eq_payoff (c : DebtChain) (k : ℕ) :
    settlementAmount c k
      = DebtContractPrimitive.debtPayoff (c.faces k)
          (c.receipts k + payment c k) := by
  unfold settlementAmount
  rw [(DebtContractPrimitive.debt_obligation
    (contractAt c k) (c.receipts k + payment c k)).2.2.1,
    face_contractAt]

#print axioms DefaultFragility.settlement_amount_eq_payoff

/-- **Settlement propagation.** The amount settled on link
`k` is exactly the payment into link `k + 1`: the upstream
settlement is the downstream receipts leg. -/
theorem settlement_amount_eq_payment_succ (c : DebtChain)
    (k : ℕ) :
    settlementAmount c k = payment c (k + 1) := by
  rw [settlement_amount_eq_payoff]
  unfold DebtContractPrimitive.debtPayoff payment
  simp only [DebtCascade.pD]

#print axioms DefaultFragility.settlement_amount_eq_payment_succ

/-- Default at link `k` exactly when the settled amount
falls below face: default is an obligation shortfall in the
settlement layer (Stage 1291
`payoff_below_face_iff_default`). -/
theorem defaultsAt_iff_settlement_short (c : DebtChain)
    (k : ℕ) :
    defaultsAt c k ↔ settlementAmount c k < c.faces k := by
  rw [settlement_amount_eq_payoff,
    DebtContractPrimitive.payoff_below_face_iff_default]
  rfl

#print axioms DefaultFragility.defaultsAt_iff_settlement_short

/-! ### Threshold shock at link `0` -/

/-- The default threshold at link `0`: receipts in excess of
face. A shock larger than this defaults link `0`. -/
def shockThreshold (c : DebtChain) : ℝ :=
  c.receipts 0 - c.faces 0

#print axioms DefaultFragility.shockThreshold

/-- The chain with link `0`'s receipts cut by `s`. -/
def shockedAtZero (c : DebtChain) (s : ℝ) : DebtChain where
  faces := c.faces
  receipts := Function.update c.receipts 0 (c.receipts 0 - s)

#print axioms DefaultFragility.shockedAtZero

/-- **Threshold computed.** A shock at link `0` defaults it
exactly when the shock exceeds the threshold
`receipts 0 - faces 0`; at the threshold itself receipts
meet face and there is no default. -/
theorem shock_default_iff (c : DebtChain) (s : ℝ) :
    defaultsAt (shockedAtZero c s) 0 ↔ shockThreshold c < s := by
  unfold defaultsAt payment shockedAtZero shockThreshold
  simp only [Function.update_self, DebtCascade.pD]
  constructor <;> intro h <;> linarith

#print axioms DefaultFragility.shock_default_iff

/-- A non-negative shock at link `0` weakly lowers every
payment downstream (Stage 809 `debt_mono`): the loss travels
even where it does not default. -/
theorem shock_lowers_payments (c : DebtChain) {s : ℝ}
    (hs : 0 ≤ s) (k : ℕ) :
    payment (shockedAtZero c s) k ≤ payment c k := by
  unfold payment shockedAtZero
  refine DebtCascade.debt_mono (Y := c.receipts)
    (Y' := Function.update c.receipts 0 (c.receipts 0 - s))
    (P := c.faces) ?_ k
  intro j
  by_cases hj : j = 0
  · subst hj
    simp only [Function.update_self]
    linarith
  · rw [Function.update_of_ne hj]

#print axioms DefaultFragility.shock_lowers_payments

/-! ### The cascade condition -/

/-- **Cascade condition.** Default passes from link `k` to
link `k + 1` exactly when downstream slack is below the
upstream shortfall (floored at zero): Stage 809
`contagion_iff` on the overlay. However healthy downstream
receipts are, a shortfall above slack defaults it. -/
theorem cascade_step_iff (c : DebtChain) (k : ℕ) :
    defaultsAt c (k + 1)
      ↔ slack c k < max (shortfall c k) 0 := by
  unfold defaultsAt slack shortfall payment
  simp only [DebtCascade.pD]
  exact DebtCascade.contagion_iff (c.faces k)
    (c.receipts k + DebtCascade.pD c.receipts c.faces k)
    (c.receipts (k + 1)) (c.faces (k + 1))

#print axioms DefaultFragility.cascade_step_iff

/-- A defaulting link pays the next enterprise strictly less
than its face (Stage 809 `default_passes`). -/
theorem default_passes_overlay (c : DebtChain) (k : ℕ)
    (hk : defaultsAt c k) :
    payment c (k + 1) < c.faces k :=
  DebtCascade.default_passes (Y := c.receipts) (P := c.faces)
    (k := k) hk

#print axioms DefaultFragility.default_passes_overlay

/-- With no slack at link `k` — downstream receipts plus the
full upstream face do not exceed the downstream face —
default at `k` is default at `k + 1`. -/
theorem cascade_next_of_no_slack (c : DebtChain) (k : ℕ)
    (hslack : slack c k ≤ 0) (hk : defaultsAt c k) :
    defaultsAt c (k + 1) := by
  rw [cascade_step_iff]
  have hpos : 0 < shortfall c k :=
    (defaultsAt_iff_shortfall_pos c k).mp hk
  have hmax : (0 : ℝ) < max (shortfall c k) 0 :=
    lt_of_lt_of_le hpos (le_max_left _ _)
  linarith

#print axioms DefaultFragility.cascade_next_of_no_slack

/-- **Cascade.** With no slack at any link from `k` on,
default at `k` is default at every later link: the shock
above threshold at the head of such a chain defaults the
whole chain. -/
theorem defaults_all_from (c : DebtChain) (k : ℕ)
    (hslack : ∀ j, k ≤ j → slack c j ≤ 0)
    (hk : defaultsAt c k) (n : ℕ) :
    defaultsAt c (k + n) := by
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    have hstep : defaultsAt c (k + n + 1) :=
      cascade_next_of_no_slack c (k + n)
        (hslack (k + n) (by omega)) ih
    rwa [show k + (n + 1) = k + n + 1 from by ring]

#print axioms DefaultFragility.defaults_all_from

/-! ### R0: no default state, viability failure retained -/

/-- **R0 has no default state.** Under ownership shares
`a k ∈ [0, 1]`, the payment out of every enterprise is at
most its receipts, for every receipts profile: there is no
default event anywhere in the chain (Stage 809
`own_never_defaults`). -/
theorem r0_no_default (Y a : ℕ → ℝ)
    (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k ≤ 1) (k : ℕ) :
    DebtCascade.pO Y a (k + 1) ≤ Y k + DebtCascade.pO Y a k :=
  DebtCascade.own_never_defaults (Y := Y) (a := a) hY ha ha1 k

#print axioms DefaultFragility.r0_no_default

/-- In R0 the loss still travels: lower receipts anywhere
weakly lower every ownership payment downstream (Stage 809
`own_mono`), as smaller receipts rather than default events. -/
theorem r0_loss_travels (Y Y' a : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (h : ∀ k, Y' k ≤ Y k) (k : ℕ) :
    DebtCascade.pO Y' a k ≤ DebtCascade.pO Y a k :=
  DebtCascade.own_mono (Y := Y) (Y' := Y') (a := a) ha h k

#print axioms DefaultFragility.r0_loss_travels

/-- **NEGATIVE: no default is not no failure.** R0 ownership
links never default, and the R0 economy still fails: the
Stage 1275 shocked budget, rent collapsing below upkeep, is
not viable at some finite date, and the Stage 1139 upkeep
kernel is empty after the shock. Removing the default mode
does not remove failure; it changes its form. -/
theorem no_default_not_no_failure :
    (∀ (Y a : ℕ → ℝ), (∀ k, 0 ≤ Y k) → (∀ k, 0 ≤ a k) →
      (∀ k, a k ≤ 1) → ∀ k,
        DebtCascade.pO Y a (k + 1) ≤ Y k + DebtCascade.pO Y a k) ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 (2 + T)) ∧
    OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys 1 ((1 / 2) * 4) 2 0
          ((0 - 0) * 4)) = ∅ := by
  obtain ⟨T, hT, -⟩ :=
    ViabilityForever.viability_forever_witness.2.2.2
  refine ⟨fun Y a hY ha ha1 k => r0_no_default Y a hY ha ha1 k,
    ⟨T, hT⟩, ?_⟩
  exact ViabilityForever.shock_kernel_empty (q := 1) (B := 4)
    (δh := 1 / 2) (X := 0) (c' := 0) (u := 0) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

#print axioms DefaultFragility.no_default_not_no_failure

/-- **NEGATIVE: cascade needs links.** Default at a link
does not by itself imply downstream default: here link `0`
defaults (receipts `1` against face `3 / 2`) and link `1`,
with receipts `2`, pays its face in full. Whether default
passes is decided by the supplied network's slacks
(`cascade_step_iff`), so no cascade theorem exists for a
single aggregate sector with no link matrix. -/
theorem cascade_needs_links :
    ∃ Y P : ℕ → ℝ,
      Y 0 + DebtCascade.pD Y P 0 < P 0 ∧
      ¬ (Y 1 + DebtCascade.pD Y P 1 < P 1) ∧
      DebtCascade.pD Y P 2 = P 1 := by
  refine ⟨fun k => if k = 0 then 1 else 2, fun _ => 3 / 2,
    ?_, ?_, ?_⟩
  · norm_num [DebtCascade.pD]
  · show ¬ ((fun k => if k = 0 then (1 : ℝ) else 2) (0 + 1)
      + DebtCascade.pD (fun k => if k = 0 then (1 : ℝ) else 2)
          (fun _ => 3 / 2) (0 + 1) < (fun _ => (3 / 2 : ℝ)) (0 + 1))
    norm_num [DebtCascade.pD]
  · show DebtCascade.pD (fun k => if k = 0 then (1 : ℝ) else 2)
        (fun _ => 3 / 2) (1 + 1) = (fun _ => (3 / 2 : ℝ)) (0 + 1)
    norm_num [DebtCascade.pD]

#print axioms DefaultFragility.cascade_needs_links

/-! ### Witness: three links, shock at the head -/

/-- Witness faces: `3 / 2` at every link. -/
noncomputable def witnessFaces : ℕ → ℝ := fun _ => 3 / 2

#print axioms DefaultFragility.witnessFaces

/-- Witness receipts after the shock: link `0` cut from `2`
to `1`, every later link `1 / 4`. -/
noncomputable def witnessReceipts : ℕ → ℝ :=
  fun k => if k = 0 then 1 else 1 / 4

#print axioms DefaultFragility.witnessReceipts

/-- The witness chain. -/
noncomputable def witnessChain : DebtChain where
  faces := witnessFaces
  receipts := witnessReceipts

#print axioms DefaultFragility.witnessChain

/-- The unshocked chain: link `0` receipts `2`, later links
`1 / 4`, faces `3 / 2`. Its threshold is `1 / 2`, so the
shock of size `1` to `witnessChain` is above threshold. -/
noncomputable def baseChain : DebtChain where
  faces := witnessFaces
  receipts := fun k => if k = 0 then 2 else 1 / 4

#print axioms DefaultFragility.baseChain

/-- **Non-vacuity witness.** Faces `3 / 2`, receipts shocked
from `2` to `1` at link `0` (threshold `1 / 2`, shock `1`
above it; a shock of exactly `1 / 2` would not default),
later receipts `1 / 4`. Payments computed link by link:
`1` into link `1`, `5 / 4` into link `2`, `3 / 2` into link
`3`. Links `0` and `1` default, link `2` meets its face
exactly — the cascade stops where slack absorbs the
shortfall. The Stage 1215 contagion bundle holds at these
numbers. In R0 at the same receipts, ownership shares
`1 / 2` never default; the Stage 1275 budget with rent
`3 + (1 / 2)^t` against upkeep `2` is viable forever, and
its shocked form fails at a finite date. Every hypothesis
of the threshold, cascade and R0 theorems is discharged on
these numbers. -/
theorem default_fragility_witness :
    shockThreshold baseChain = 1 / 2 ∧
    defaultsAt (shockedAtZero baseChain 1) 0 ∧
    ¬ defaultsAt (shockedAtZero baseChain (1 / 2)) 0 ∧
    payment witnessChain 1 = 1 ∧
    payment witnessChain 2 = 5 / 4 ∧
    payment witnessChain 3 = 3 / 2 ∧
    defaultsAt witnessChain 0 ∧
    defaultsAt witnessChain 1 ∧
    ¬ defaultsAt witnessChain 2 ∧
    payment witnessChain 1 < witnessFaces 0 ∧
    settlementAmount witnessChain 0 = 1 ∧
    settlementAmount witnessChain 0 < witnessChain.faces 0 ∧
    (∀ k, DebtCascade.pO witnessReceipts (fun _ => 1 / 2)
        (k + 1)
      ≤ witnessReceipts k
        + DebtCascade.pO witnessReceipts (fun _ => 1 / 2) k) ∧
    ViabilityForever.ViableForever
        ViabilityForever.witnessBudget (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 (2 + T)) := by
  have hY : ∀ k, 0 ≤ witnessReceipts k := by
    intro k
    unfold witnessReceipts
    split <;> norm_num
  have hcontagion := ComputeEnterpriseResolution.contagion_form
    (Y := witnessReceipts) (a := fun _ => 1 / 2)
    (P := witnessFaces) (k := 0) (3 / 2) 1 (1 / 4) (3 / 2) hY
    (fun k => by norm_num) (fun k => by norm_num)
    (by norm_num [witnessReceipts])
    (by norm_num [witnessReceipts, witnessFaces,
      DebtCascade.pD])
  obtain ⟨T, hT, -⟩ :=
    ViabilityForever.viability_forever_witness.2.2.2
  refine ⟨by norm_num [shockThreshold, baseChain, witnessFaces],
    (shock_default_iff baseChain 1).mpr
      (by norm_num [shockThreshold, baseChain, witnessFaces]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcontagion.2.1, ?_, ?_,
    fun k => r0_no_default witnessReceipts (fun _ => 1 / 2) hY
      (fun k => by norm_num) (fun k => by norm_num) k,
    ViabilityForever.viability_forever_witness.1, ⟨T, hT⟩⟩
  · rw [shock_default_iff]
    norm_num [shockThreshold, baseChain, witnessFaces]
  · show payment witnessChain (0 + 1) = 1
    norm_num [payment, witnessChain, witnessReceipts,
      witnessFaces, DebtCascade.pD]
  · show payment witnessChain (1 + 1) = 5 / 4
    norm_num [payment, witnessChain, witnessReceipts,
      witnessFaces, DebtCascade.pD]
  · show payment witnessChain (2 + 1) = 3 / 2
    norm_num [payment, witnessChain, witnessReceipts,
      witnessFaces, DebtCascade.pD]
  · norm_num [defaultsAt, payment, witnessChain,
      witnessReceipts, witnessFaces, DebtCascade.pD]
  · show defaultsAt witnessChain (0 + 1)
    norm_num [defaultsAt, payment, witnessChain,
      witnessReceipts, witnessFaces, DebtCascade.pD]
  · show ¬ defaultsAt witnessChain (1 + 1)
    norm_num [defaultsAt, payment, witnessChain,
      witnessReceipts, witnessFaces, DebtCascade.pD]
  · rw [settlement_amount_eq_payment_succ]
    show payment witnessChain (0 + 1) = 1
    norm_num [payment, witnessChain, witnessReceipts,
      witnessFaces, DebtCascade.pD]
  · rw [settlement_amount_eq_payment_succ]
    show payment witnessChain (0 + 1) < witnessChain.faces 0
    norm_num [payment, witnessChain, witnessReceipts,
      witnessFaces, DebtCascade.pD]

#print axioms DefaultFragility.default_fragility_witness

end DefaultFragility
