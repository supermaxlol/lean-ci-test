/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractFormation
import RightsObligations
import PriorityWaterfall
import DisputeFinality

/-!
# Legal contract enforceability framework (Stage 1413)

Roadmap 1367--1416, Milestone 20 (1412--1416), Stage 1413: map formal
contracts and recognised economic rights to actual legal systems and
enforcement processes. The landed base already has the pieces separately: a
formed contract has both parties' consent, no self-acceptance, no third-party
formation, no formation on mismatched terms, and enforceable terms on both
sides (`ContractFormation.forms_both_consent`, `no_self_acceptance`,
`third_party_no_form`, `mismatch_no_form`, `forms_enforceable`, Stage 1065);
total duties equal total rights over a book of obligations and with nothing
recognised no duty arises (`RightsObligations.duty_eq_right`,
`no_recognition_no_duty`, Stage 1064); priority payments total the lesser of
the fund and the claims, never exceed the claims class by class, and pay the
same total as pro-rata (`PriorityWaterfall.total_priority`, `pay_le`,
`same_total`, `example_priority`, `example_prorata`, Stage 419); and a paid
item in the dispute system was admissible, final and not reversed, while a
reversed item is unpaid (`DisputeFinality.paid_final`, `reversed_unpaid`,
Stage 1068). The neighbouring stages state the rest of the programme in prose
for this stage: comparative constitutional economics (1412) behind it in
Milestone 20, and operational integrity (1414), transition pilots (1415) and
the general release (1416) ahead of it, with the matched comparison (1410) and
out-of-sample validation (1411) behind it in Milestone 19. What no landed
stage joins is the enforceability question stated before any legal system is
consulted: given a formal claim, the amount a stated legal route recognises
and documents, its secured part against stated collateral, debtor assets
behind senior claims, the costs of enforcement, what was in fact collected
against judgment and against a settlement offer, escrow held and released,
limitation and appeal windows against elapsed time, a guarantee against
guarantor assets, and a reserve against its requirement, which differences the
stated numbers support, which they do not, and exactly where the boundaries
lie -- recognition below the formal claim, collateral and residual assets
below the secured claim, enforcement costs above the amount collected, and
elapsed time beyond the stated limitation period. This stage builds that join.

The restricted layer is one stated claim on one stated legal route, with no
legal system in hand and none claimed. Every number is a supplied parameter or
supplied outcome of a route that would have to be identified and run in the
real world before any of these numbers existed. A statement here is
conditional arithmetic: if the formal, recognised, secured, collected and cost
figures take these values, then the gap, shortfall, net recovery or remaining
window must take that value. Nothing is filed, pleaded, judged or collected in
this layer. A recognised amount equal to the formal claim is an equality of
two supplied numbers, not a holding that any right is valid, and a positive
net recovery is not a prediction that enforcement will succeed, be lawful, or
be worth its cost.

Legal enforceability is not validated by this stage and cannot be validated by
a Lean proof. Whether a contract is valid, whether a right is recognised,
whether security is perfected, which claims rank ahead of which, whether a
limitation period has run, and whether a judgment can be executed against
actual assets are questions for the law of a stated jurisdiction, answered by
qualified legal advice, court and registry practice, and independent real-
world validation. The same holds for Shariah compliance of any contract form:
no result here certifies it. What the formal layer can do, and does, is fix
the arithmetic a legal assessment would have to report, so that a gap between
formal rights and recognised, collected, net amounts cannot be hidden inside a
single headline figure.

The framework is deliberately two-sided. Recognition can fall short of the
formal claim; collateral can cover the secured claim while residual assets
behind senior claims do not; a judgment can exceed collection, and collection
can exceed a settlement offer while net recovery after costs falls below it.
The headline joins the differences without collapsing them into a single
enforceability score, and the NEGATIVEs mark where a single-criterion reading
breaks.

**Results.**

* `recognition_and_documentation`: the recognition gap is formal less
  recognised claim, positive exactly when recognition falls short; the
  recognised ratio is below one exactly when the recognised amount is below a
  positive formal claim; the documented gap is formal less documented claim.
* `secured_unsecured_and_collateral`: the unsecured part is formal claim less
  secured claim and the parts sum to the formal claim; the collateral surplus
  is collateral less secured claim, non-negative exactly when the secured
  claim is within collateral.
* `priority_and_residual_assets`: residual assets are debtor assets less
  senior claims less the secured claim, non-negative exactly when senior and
  secured claims fit inside assets, and the three parts sum to assets.
* `judgment_collection_shortfall`: the collection shortfall is judgment less
  collected amount, positive exactly when collection falls short of judgment;
  the collected ratio is below one exactly when collection is below a positive
  judgment.
* `enforcement_cost_and_net_recovery`: total stated cost is enforcement,
  legal, filing and dispute cost together; net recovery is collected less
  total cost, below the collected amount at positive cost, and the settlement
  gap over net recovery has its stated sign form.
* `escrow_release_and_reserve`: escrow unreleased is held less released, non-
  negative exactly when release is within what is held; the reserve surplus is
  reserve held less reserve required, with its sign form.
* `limitation_and_appeal_windows`: limitation remaining is the period less
  elapsed time, positive exactly when elapsed time is inside the period and
  non-positive exactly when it is not; the appeal window remaining has the
  same forms.
* `guarantee_and_cover`: cover surplus is debtor assets plus guarantee less
  formal claim, non-negative exactly when the formal claim fits inside assets
  and guarantee together; the guarantor surplus is guarantor assets less the
  guarantee.
* `settlement_vs_enforcement`: the settlement offer less net recovery is the
  settlement gap, positive exactly when the offer exceeds net recovery; break-
  even collection is the offer plus total cost, at which net recovery equals
  the offer.
* `enforceability_criteria`: the stated route meets the stated criteria
  exactly when collateral covers the secured claim, senior and secured claims
  fit inside assets, elapsed times fit inside both windows, release fits
  inside escrow held, and the reserve meets its requirement, stated as non-
  negative differences.
* `joint_legal_route`: under collateral cover, asset cover, open windows and
  reserve cover, the corresponding surpluses and remaining windows are non-
  negative or positive and the recognition gap and net recovery take their
  stated forms.
* `scale_and_units_legal`: scaling the formal and recognised claims by a
  common non-zero factor leaves their ratio unchanged; scaling collected
  amount and total cost scales net recovery; per-unit figures times their base
  return the amount.
* `legal_contract_enforceability_framework` (headline): under the stated cover
  and window conditions, collateral and reserve surpluses are non-negative,
  both windows remain open, and the recognition gap, collection shortfall, net
  recovery and settlement gap take their stated forms.
* `recognition_gap_NEGATIVE` (NEGATIVE): formal claim `1000` with recognised
  `800` leaves a gap of `200` and ratio `4 / 5`; recognised `0` leaves the
  whole `1000` unrecognised. A formal right at stated numbers is not a
  recognised amount.
* `collateral_and_priority_shortfall_NEGATIVE` (NEGATIVE): secured claim `600`
  against collateral `450` leaves surplus `-150`, and assets `500` behind
  senior claims `200` leave residual `-300` against the secured claim.
  Priority and collateral shortfalls are not cured by the formal claim.
* `enforcement_costs_exceed_recovery_NEGATIVE` (NEGATIVE): collected `100`
  against total cost `130` leaves net recovery `-30`, below a settlement offer
  of `90`. Winning and collecting at stated numbers is not net recovery.
* `limitation_and_appeal_expired_NEGATIVE` (NEGATIVE): limitation period `6`
  with elapsed `7` leaves remaining `-1`, and appeal window `30` with elapsed
  `45` leaves `-15`. Elapsed time beyond a stated window closes that route as
  arithmetic.
* `cited_legal_legs`: landed legs cited whole -- formed contracts carrying
  both consents, no self-acceptance, no third-party or mismatched formation,
  and enforceable terms (Stage 1065); total duties equal to total rights and
  no recognition, no duty (Stage 1064); priority totals, class-by-class
  bounds, equal priority and pro-rata totals, and the two worked examples
  (Stage 419); paid items admissible, final and unreversed, and reversed items
  unpaid (Stage 1068).
* `witness_concrete`: formal claim `1000`, recognised `800`, documented `900`,
  secured `600`, collateral `750`, debtor assets `900`, senior claims `200`,
  enforcement cost `50`, legal fee `30`, filing fee `20`, dispute cost `40`,
  collected `720`, judgment `800`, settlement offer `650`, escrow held `300`,
  released `240`, limitation period `6`, elapsed `2`, appeal window `30`,
  appeal elapsed `10`, guarantee `200`, guarantor assets `500`, reserve held
  `100`, reserve required `80`; recognition gap `200`, unsecured part `400`,
  collateral surplus `150`, residual assets `100`, collection shortfall `80`,
  total cost `140`, net recovery `580`, settlement gap `70`, escrow unreleased
  `60`, limitation remaining `4`, appeal remaining `20`.

**Supplied:** formal, recognised and documented claim; secured claim and
collateral value; debtor assets and senior claims; enforcement, legal, filing
and dispute costs; collected amount, judgment amount and settlement offer;
escrow held and released; limitation period and elapsed time; appeal window
and appeal elapsed time; guarantee amount and guarantor assets; reserve held
and reserve required. No legal system, court, registry, contract or claim is
supplied or claimed in hand; these are the parameters and outcomes a legal
enforceability assessment would have to report, at whatever values it reports
them, for a route identified outside this layer.
**Derived:** recognition and documented gaps and ratios; the unsecured part;
collateral, residual-asset, cover, guarantor and reserve surpluses; collection
shortfall and ratio; total cost, net recovery and the settlement gap; escrow
unreleased; limitation and appeal time remaining; the stated criteria
conjunction; and all four NEGATIVEs.

**Built on.** `ContractFormation` (Stage 1065), `RightsObligations` (Stage
1064), `PriorityWaterfall` (Stage 419), `DisputeFinality` (Stage 1068), cited
as proved there, not re-derived. Neighbouring stages 1410, 1411, 1412 and 1414
--1416 are prose-cited only, not imported.

**Status: PARTIAL.** The one-claim, one-route enforceability arithmetic is
complete as stated. Not yet joined: operational integrity and adversarial
resilience (1414); transition pilots (1415); the general release (1416); the
constitutional comparison behind the design (1412), the matched financial
architecture comparison (1410) or out-of-sample validation (1411); any actual
legal system, jurisdiction, court, registry or enforcement process; perfection
and priority as matters of law; limitation, appeal and execution as matters of
procedure; insolvency ranking in a real estate; causal attribution of any gap
to a legal feature; join to landed GE.

**Not claimed.** No legal system is in hand and none is claimed; legal
enforceability, validity of any contract, recognition of any right, perfection
of any security, priority of any claim, and Shariah compliance of any contract
form are not validated here and cannot be certified by Lean proofs -- they
need independent real-world legal validation in a stated jurisdiction.
Supplied numbers are not parameters or outcomes of any real contract, claim,
court case, registry or jurisdiction, estimates, or forecasts; a recognised
amount equal to the formal claim is not a holding that a right is valid; a
positive net recovery is not a prediction that enforcement will succeed or be
lawful; collateral cover at stated numbers is not proof that security is
perfected or that collateral can be realised; an open limitation window at
stated numbers is not advice that a claim is in time; no number about any real
country, court, firm or household. -/

namespace LegalContractEnforceabilityFramework

noncomputable section

/-- One stated claim on one stated legal route. Each field on its own line with its
own type. -/
structure EnforceabilitySystem where
  formalClaim : ℝ
  recognisedClaim : ℝ
  documentedClaim : ℝ
  securedClaim : ℝ
  collateralValue : ℝ
  debtorAssets : ℝ
  seniorClaims : ℝ
  enforcementCost : ℝ
  legalFee : ℝ
  filingFee : ℝ
  disputeCost : ℝ
  collectedAmount : ℝ
  judgmentAmount : ℝ
  settlementOffer : ℝ
  escrowHeld : ℝ
  escrowReleased : ℝ
  limitationPeriod : ℝ
  elapsedTime : ℝ
  appealWindow : ℝ
  appealElapsed : ℝ
  guaranteeAmount : ℝ
  guarantorAssets : ℝ
  reserveHeld : ℝ
  reserveRequired : ℝ

#print axioms LegalContractEnforceabilityFramework.EnforceabilitySystem

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms LegalContractEnforceabilityFramework.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms LegalContractEnforceabilityFramework.ratioOf

/-- Net recovery at a stated collected amount and total stated cost. -/
def netRecoveryOf (collected : ℝ) (cost : ℝ) : ℝ := collected - cost

#print axioms LegalContractEnforceabilityFramework.netRecoveryOf

/-- Cover surplus at stated assets, guarantee and claim. -/
def coverSurplusOf (assets : ℝ) (guarantee : ℝ) (claim : ℝ) : ℝ :=
  assets + guarantee - claim

#print axioms LegalContractEnforceabilityFramework.coverSurplusOf

/-- Time remaining in a stated window after stated elapsed time. -/
def remainingOf (window : ℝ) (elapsed : ℝ) : ℝ := window - elapsed

#print axioms LegalContractEnforceabilityFramework.remainingOf

/-- Total stated cost of a legal route from its four stated parts. -/
def totalCostOf (enforcement : ℝ) (legal : ℝ) (filing : ℝ)
    (dispute : ℝ) : ℝ :=
  enforcement + legal + filing + dispute

#print axioms LegalContractEnforceabilityFramework.totalCostOf

/-- Recognition gap: formal less recognised claim. -/
def recognitionGap (s : EnforceabilitySystem) : ℝ :=
  differenceOf s.formalClaim s.recognisedClaim

#print axioms LegalContractEnforceabilityFramework.recognitionGap

/-- Collection shortfall: judgment less collected amount. -/
def collectionShortfall (s : EnforceabilitySystem) : ℝ :=
  differenceOf s.judgmentAmount s.collectedAmount

#print axioms LegalContractEnforceabilityFramework.collectionShortfall

/-- Escrow unreleased: held less released. -/
def escrowUnreleased (s : EnforceabilitySystem) : ℝ :=
  differenceOf s.escrowHeld s.escrowReleased

#print axioms LegalContractEnforceabilityFramework.escrowUnreleased

/-- Limitation time remaining at the stated period and elapsed time. -/
def limitationRemaining (s : EnforceabilitySystem) : ℝ :=
  remainingOf s.limitationPeriod s.elapsedTime

#print axioms LegalContractEnforceabilityFramework.limitationRemaining

/-- Unsecured part of the formal claim. -/
def unsecuredPart (s : EnforceabilitySystem) : ℝ :=
  differenceOf s.formalClaim s.securedClaim

#print axioms LegalContractEnforceabilityFramework.unsecuredPart

/-- The concrete witness system. -/
def witnessSystem : EnforceabilitySystem where
  formalClaim := 1000
  recognisedClaim := 800
  documentedClaim := 900
  securedClaim := 600
  collateralValue := 750
  debtorAssets := 900
  seniorClaims := 200
  enforcementCost := 50
  legalFee := 30
  filingFee := 20
  disputeCost := 40
  collectedAmount := 720
  judgmentAmount := 800
  settlementOffer := 650
  escrowHeld := 300
  escrowReleased := 240
  limitationPeriod := 6
  elapsedTime := 2
  appealWindow := 30
  appealElapsed := 10
  guaranteeAmount := 200
  guarantorAssets := 500
  reserveHeld := 100
  reserveRequired := 80

#print axioms LegalContractEnforceabilityFramework.witnessSystem

/-- **Recognition and documentation.** The recognition gap is formal less recognised
claim, positive exactly when recognition falls short; the recognised ratio is below
one exactly when the recognised amount is below a positive formal claim; the
documented gap is formal less documented claim. -/
theorem recognition_and_documentation (s : EnforceabilitySystem) :
    (recognitionGap s = s.formalClaim - s.recognisedClaim) ∧
    (0 < recognitionGap s ↔ s.recognisedClaim < s.formalClaim) ∧
    (recognitionGap s = 0 ↔ s.formalClaim = s.recognisedClaim) ∧
    (0 < s.formalClaim →
      (ratioOf s.recognisedClaim s.formalClaim < 1 ↔
        s.recognisedClaim < s.formalClaim)) ∧
    (s.formalClaim - s.documentedClaim =
      differenceOf s.formalClaim s.documentedClaim) ∧
    (s.recognisedClaim = s.formalClaim - recognitionGap s) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_⟩
  · unfold recognitionGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold recognitionGap differenceOf
    constructor <;> intro h <;> linarith
  · intro hformal
    unfold ratioOf
    rw [div_lt_one hformal]
  · unfold recognitionGap differenceOf
    ring

#print axioms LegalContractEnforceabilityFramework.recognition_and_documentation

/-- **Secured, unsecured and collateral.** The unsecured part is formal claim less
secured claim and the parts sum to the formal claim; the collateral surplus is
collateral less secured claim, non-negative exactly when the secured claim is
within collateral. -/
theorem secured_unsecured_and_collateral (s : EnforceabilitySystem) :
    (s.formalClaim - s.securedClaim =
      differenceOf s.formalClaim s.securedClaim) ∧
    (s.securedClaim + (s.formalClaim - s.securedClaim) =
      s.formalClaim) ∧
    (0 ≤ s.collateralValue - s.securedClaim ↔
      s.securedClaim ≤ s.collateralValue) ∧
    (0 < s.securedClaim →
      (ratioOf s.collateralValue s.securedClaim < 1 ↔
        s.collateralValue < s.securedClaim)) ∧
    (s.collateralValue - s.securedClaim =
      (s.collateralValue - s.formalClaim) +
        (s.formalClaim - s.securedClaim)) ∧
    (∀ (extra : ℝ), (s.collateralValue + extra) - s.securedClaim =
        (s.collateralValue - s.securedClaim) + extra) := by
  refine ⟨rfl, by ring, ?_, ?_, by ring, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hsecured
    unfold ratioOf
    rw [div_lt_one hsecured]
  · intro extra
    ring

#print axioms LegalContractEnforceabilityFramework.secured_unsecured_and_collateral

/-- **Priority and residual assets.** Residual assets are debtor assets less senior
claims less the secured claim, non-negative exactly when senior and secured claims
fit inside assets, and the three parts sum to assets. -/
theorem priority_and_residual_assets (s : EnforceabilitySystem) :
    (s.debtorAssets - s.seniorClaims - s.securedClaim =
      s.debtorAssets - (s.seniorClaims + s.securedClaim)) ∧
    (0 ≤ s.debtorAssets - s.seniorClaims - s.securedClaim ↔
      s.seniorClaims + s.securedClaim ≤ s.debtorAssets) ∧
    (s.seniorClaims + s.securedClaim +
        (s.debtorAssets - s.seniorClaims - s.securedClaim) =
      s.debtorAssets) ∧
    (s.seniorClaims ≤ s.debtorAssets →
      s.securedClaim ≤ s.debtorAssets - s.seniorClaims →
      s.seniorClaims + s.securedClaim ≤ s.debtorAssets) ∧
    (∀ (extra : ℝ), (s.debtorAssets + extra) - s.seniorClaims -
        s.securedClaim =
        (s.debtorAssets - s.seniorClaims - s.securedClaim) + extra) ∧
    (s.debtorAssets - s.seniorClaims - s.securedClaim < 0 ↔
      s.debtorAssets < s.seniorClaims + s.securedClaim) := by
  refine ⟨by ring, ?_, by ring, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hsenior hsecured
    linarith
  · intro extra
    ring
  · constructor <;> intro h <;> linarith

#print axioms LegalContractEnforceabilityFramework.priority_and_residual_assets

/-- **Judgment and collection shortfall.** The collection shortfall is judgment less
collected amount, positive exactly when collection falls short of judgment; the
collected ratio is below one exactly when collection is below a positive
judgment. -/
theorem judgment_collection_shortfall (s : EnforceabilitySystem) :
    (collectionShortfall s = s.judgmentAmount - s.collectedAmount) ∧
    (0 < collectionShortfall s ↔
      s.collectedAmount < s.judgmentAmount) ∧
    (collectionShortfall s = 0 ↔
      s.judgmentAmount = s.collectedAmount) ∧
    (0 < s.judgmentAmount →
      (ratioOf s.collectedAmount s.judgmentAmount < 1 ↔
        s.collectedAmount < s.judgmentAmount)) ∧
    (s.collectedAmount = s.judgmentAmount - collectionShortfall s) ∧
    (∀ (extra : ℝ), s.judgmentAmount - (s.collectedAmount + extra) =
        collectionShortfall s - extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold collectionShortfall differenceOf
    constructor <;> intro h <;> linarith
  · unfold collectionShortfall differenceOf
    constructor <;> intro h <;> linarith
  · intro hjudgment
    unfold ratioOf
    rw [div_lt_one hjudgment]
  · unfold collectionShortfall differenceOf
    ring
  · intro extra
    unfold collectionShortfall differenceOf
    ring

#print axioms LegalContractEnforceabilityFramework.judgment_collection_shortfall

/-- **Enforcement cost and net recovery.** Total stated cost is enforcement, legal,
filing and dispute cost together; net recovery is collected less total cost, below
the collected amount at positive cost, and the settlement gap over net recovery
has its stated sign form. -/
theorem enforcement_cost_and_net_recovery (s : EnforceabilitySystem) :
    (totalCostOf s.enforcementCost s.legalFee s.filingFee
        s.disputeCost =
      s.enforcementCost + s.legalFee + s.filingFee + s.disputeCost) ∧
    (netRecoveryOf s.collectedAmount
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) =
      s.collectedAmount - (s.enforcementCost + s.legalFee +
        s.filingFee + s.disputeCost)) ∧
    (0 < totalCostOf s.enforcementCost s.legalFee s.filingFee
        s.disputeCost →
      netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) < s.collectedAmount) ∧
    (0 < s.settlementOffer - netRecoveryOf s.collectedAmount
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) ↔
      netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) < s.settlementOffer) ∧
    (netRecoveryOf s.collectedAmount 0 = s.collectedAmount) ∧
    (∀ (extra : ℝ), netRecoveryOf (s.collectedAmount + extra)
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) =
        netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold netRecoveryOf totalCostOf
    ring
  · intro hcost
    unfold netRecoveryOf
    linarith
  · constructor <;> intro h <;> linarith
  · unfold netRecoveryOf
    ring
  · intro extra
    unfold netRecoveryOf
    ring

#print axioms LegalContractEnforceabilityFramework.enforcement_cost_and_net_recovery

/-- **Escrow release and reserve.** Escrow unreleased is held less released,
non-negative exactly when release is within what is held; the reserve surplus is
reserve held less reserve required, with its sign form. -/
theorem escrow_release_and_reserve (s : EnforceabilitySystem) :
    (escrowUnreleased s = s.escrowHeld - s.escrowReleased) ∧
    (0 ≤ escrowUnreleased s ↔ s.escrowReleased ≤ s.escrowHeld) ∧
    (escrowUnreleased s = 0 ↔ s.escrowHeld = s.escrowReleased) ∧
    (0 ≤ s.reserveHeld - s.reserveRequired ↔
      s.reserveRequired ≤ s.reserveHeld) ∧
    (0 < s.escrowHeld →
      (ratioOf s.escrowReleased s.escrowHeld < 1 ↔
        s.escrowReleased < s.escrowHeld)) ∧
    (s.escrowReleased + escrowUnreleased s = s.escrowHeld) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold escrowUnreleased differenceOf
    constructor <;> intro h <;> linarith
  · unfold escrowUnreleased differenceOf
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro hheld
    unfold ratioOf
    rw [div_lt_one hheld]
  · unfold escrowUnreleased differenceOf
    ring

#print axioms LegalContractEnforceabilityFramework.escrow_release_and_reserve

/-- **Limitation and appeal windows.** Limitation remaining is the period less
elapsed time, positive exactly when elapsed time is inside the period and
non-positive exactly when it is not; the appeal window remaining has the same
forms. -/
theorem limitation_and_appeal_windows (s : EnforceabilitySystem) :
    (limitationRemaining s = s.limitationPeriod - s.elapsedTime) ∧
    (0 < limitationRemaining s ↔ s.elapsedTime < s.limitationPeriod) ∧
    (limitationRemaining s ≤ 0 ↔ s.limitationPeriod ≤ s.elapsedTime) ∧
    (remainingOf s.appealWindow s.appealElapsed =
      s.appealWindow - s.appealElapsed) ∧
    (0 < remainingOf s.appealWindow s.appealElapsed ↔
      s.appealElapsed < s.appealWindow) ∧
    (∀ (window : ℝ), ∀ (elapsed : ℝ),
      remainingOf window elapsed + elapsed = window) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold limitationRemaining remainingOf
    constructor <;> intro h <;> linarith
  · unfold limitationRemaining remainingOf
    constructor <;> intro h <;> linarith
  · unfold remainingOf
    constructor <;> intro h <;> linarith
  · intro window elapsed
    unfold remainingOf
    ring

#print axioms LegalContractEnforceabilityFramework.limitation_and_appeal_windows

/-- **Guarantee and cover.** Cover surplus is debtor assets plus guarantee less
formal claim, non-negative exactly when the formal claim fits inside assets and
guarantee together; the guarantor surplus is guarantor assets less the
guarantee. -/
theorem guarantee_and_cover (s : EnforceabilitySystem) :
    (coverSurplusOf s.debtorAssets s.guaranteeAmount s.formalClaim =
      s.debtorAssets + s.guaranteeAmount - s.formalClaim) ∧
    (0 ≤ coverSurplusOf s.debtorAssets s.guaranteeAmount
        s.formalClaim ↔
      s.formalClaim ≤ s.debtorAssets + s.guaranteeAmount) ∧
    (0 ≤ s.guarantorAssets - s.guaranteeAmount ↔
      s.guaranteeAmount ≤ s.guarantorAssets) ∧
    (coverSurplusOf s.debtorAssets s.guaranteeAmount s.formalClaim -
        coverSurplusOf s.debtorAssets 0 s.formalClaim =
      s.guaranteeAmount) ∧
    (s.formalClaim + coverSurplusOf s.debtorAssets s.guaranteeAmount
        s.formalClaim = s.debtorAssets + s.guaranteeAmount) ∧
    (∀ (extra : ℝ), coverSurplusOf s.debtorAssets
        (s.guaranteeAmount + extra) s.formalClaim =
        coverSurplusOf s.debtorAssets s.guaranteeAmount
          s.formalClaim + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · unfold coverSurplusOf
    ring
  · unfold coverSurplusOf
    ring
  · intro extra
    unfold coverSurplusOf
    ring

#print axioms LegalContractEnforceabilityFramework.guarantee_and_cover

/-- **Settlement against enforcement.** The settlement offer less net recovery is
the settlement gap, positive exactly when the offer exceeds net recovery;
break-even collection is the offer plus total cost, at which net recovery equals
the offer. -/
theorem settlement_vs_enforcement (s : EnforceabilitySystem) :
    (s.settlementOffer - netRecoveryOf s.collectedAmount
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) =
      s.settlementOffer - s.collectedAmount +
        (s.enforcementCost + s.legalFee + s.filingFee +
          s.disputeCost)) ∧
    (netRecoveryOf (s.settlementOffer +
        totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost)
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) = s.settlementOffer) ∧
    (s.settlementOffer + totalCostOf s.enforcementCost s.legalFee
        s.filingFee s.disputeCost < s.collectedAmount →
      s.settlementOffer < netRecoveryOf s.collectedAmount
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost)) ∧
    (0 < s.formalClaim →
      (ratioOf s.settlementOffer s.formalClaim < 1 ↔
        s.settlementOffer < s.formalClaim)) ∧
    (s.settlementOffer - netRecoveryOf s.collectedAmount
        (totalCostOf s.enforcementCost s.legalFee s.filingFee
          s.disputeCost) = 0 ↔
      netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) = s.settlementOffer) ∧
    (∀ (extra : ℝ), (s.settlementOffer + extra) -
        netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) =
        (s.settlementOffer - netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost)) + extra) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold netRecoveryOf totalCostOf
    ring
  · unfold netRecoveryOf
    ring
  · intro hcollect
    unfold netRecoveryOf
    linarith
  · intro hformal
    unfold ratioOf
    rw [div_lt_one hformal]
  · constructor <;> intro h <;> linarith
  · intro extra
    ring

#print axioms LegalContractEnforceabilityFramework.settlement_vs_enforcement

/-- **Enforceability criteria.** The stated route meets the stated criteria exactly
when collateral covers the secured claim, senior and secured claims fit inside
assets, elapsed times fit inside both windows, release fits inside escrow held,
and the reserve meets its requirement, stated as non-negative differences; a
negative collateral surplus rules the criteria out. -/
theorem enforceability_criteria (s : EnforceabilitySystem) :
    ((s.securedClaim ≤ s.collateralValue ∧
        s.seniorClaims + s.securedClaim ≤ s.debtorAssets ∧
        s.elapsedTime ≤ s.limitationPeriod ∧
        s.appealElapsed ≤ s.appealWindow ∧
        s.escrowReleased ≤ s.escrowHeld ∧
        s.reserveRequired ≤ s.reserveHeld) ↔
      (0 ≤ s.collateralValue - s.securedClaim ∧
        0 ≤ s.debtorAssets - s.seniorClaims - s.securedClaim ∧
        0 ≤ limitationRemaining s ∧
        0 ≤ remainingOf s.appealWindow s.appealElapsed ∧
        0 ≤ escrowUnreleased s ∧
        0 ≤ s.reserveHeld - s.reserveRequired)) ∧
    (s.collateralValue - s.securedClaim < 0 →
      ¬ (s.securedClaim ≤ s.collateralValue)) ∧
    (limitationRemaining s < 0 →
      ¬ (s.elapsedTime ≤ s.limitationPeriod)) ∧
    (escrowUnreleased s < 0 → ¬ (s.escrowReleased ≤ s.escrowHeld)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold limitationRemaining remainingOf escrowUnreleased
      differenceOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
  · intro hsurplus hle
    linarith
  · intro hremaining hle
    unfold limitationRemaining remainingOf at hremaining
    linarith
  · intro hunreleased hle
    unfold escrowUnreleased differenceOf at hunreleased
    linarith

#print axioms LegalContractEnforceabilityFramework.enforceability_criteria

/-- **Joint legal route.** Under collateral cover, asset cover, open windows and
reserve cover, the corresponding surpluses and remaining windows are
non-negative or positive and the recognition gap and net recovery take their
stated forms. -/
theorem joint_legal_route (s : EnforceabilitySystem) :
    (s.securedClaim ≤ s.collateralValue →
      s.seniorClaims + s.securedClaim ≤ s.debtorAssets →
      s.elapsedTime < s.limitationPeriod →
      s.appealElapsed < s.appealWindow →
      s.reserveRequired ≤ s.reserveHeld →
      (0 ≤ s.collateralValue - s.securedClaim) ∧
      (0 ≤ s.debtorAssets - s.seniorClaims - s.securedClaim) ∧
      (0 < limitationRemaining s) ∧
      (0 < remainingOf s.appealWindow s.appealElapsed) ∧
      (0 ≤ s.reserveHeld - s.reserveRequired) ∧
      (recognitionGap s = s.formalClaim - s.recognisedClaim) ∧
      (netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) =
        s.collectedAmount - (s.enforcementCost + s.legalFee +
          s.filingFee + s.disputeCost))) ∧
    (s.securedClaim ≤ s.collateralValue →
      0 ≤ s.collateralValue - s.securedClaim) ∧
    (s.elapsedTime < s.limitationPeriod →
      0 < limitationRemaining s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hcollateral hassets hlimitation happeal hreserve
    refine ⟨by linarith, by linarith,
      (limitation_and_appeal_windows s).2.1 hlimitation,
      (limitation_and_appeal_windows s).2.2.2.2.1 happeal,
      by linarith, rfl,
      (enforcement_cost_and_net_recovery s).2.1⟩
  · intro hcollateral
    linarith
  · intro hlimitation
    exact (limitation_and_appeal_windows s).2.1 hlimitation

#print axioms LegalContractEnforceabilityFramework.joint_legal_route

/-- **Scale and units for a legal route.** Scaling the formal and recognised claims
by a common non-zero factor leaves their ratio unchanged; scaling collected
amount and total cost scales net recovery; a per-unit figure times its base
returns the amount. -/
theorem scale_and_units_legal (s : EnforceabilitySystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.recognisedClaim)
          (factor * s.formalClaim) =
        ratioOf s.recognisedClaim s.formalClaim) ∧
    (∀ (factor : ℝ), netRecoveryOf (factor * s.collectedAmount)
        (factor * totalCostOf s.enforcementCost s.legalFee
          s.filingFee s.disputeCost) =
        factor * netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost)) ∧
    (s.formalClaim ≠ 0 →
      s.recognisedClaim / s.formalClaim * s.formalClaim =
        s.recognisedClaim) ∧
    (∀ (factor : ℝ), coverSurplusOf (factor * s.debtorAssets)
        (factor * s.guaranteeAmount) (factor * s.formalClaim) =
        factor * coverSurplusOf s.debtorAssets s.guaranteeAmount
          s.formalClaim) ∧
    (∀ (factor : ℝ), remainingOf (factor * s.limitationPeriod)
        (factor * s.elapsedTime) =
        factor * limitationRemaining s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.recognisedClaim s.formalClaim hfactor
  · intro factor
    unfold netRecoveryOf
    ring
  · intro hformal
    exact div_mul_cancel₀ s.recognisedClaim hformal
  · intro factor
    unfold coverSurplusOf
    ring
  · intro factor
    unfold remainingOf limitationRemaining
    ring

#print axioms LegalContractEnforceabilityFramework.scale_and_units_legal

/-- **Headline: legal contract enforceability framework.** Under the stated cover
and window conditions, collateral and reserve surpluses are non-negative, both
windows remain open, and the recognition gap, collection shortfall, net recovery
and settlement gap take their stated forms. -/
theorem legal_contract_enforceability_framework
    (s : EnforceabilitySystem) :
    (s.securedClaim ≤ s.collateralValue →
      s.seniorClaims + s.securedClaim ≤ s.debtorAssets →
      s.elapsedTime < s.limitationPeriod →
      s.appealElapsed < s.appealWindow →
      s.reserveRequired ≤ s.reserveHeld →
      (0 ≤ s.collateralValue - s.securedClaim) ∧
      (0 ≤ s.reserveHeld - s.reserveRequired) ∧
      (0 < limitationRemaining s) ∧
      (0 < remainingOf s.appealWindow s.appealElapsed) ∧
      (recognitionGap s = s.formalClaim - s.recognisedClaim) ∧
      (collectionShortfall s =
        s.judgmentAmount - s.collectedAmount) ∧
      (netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) =
        s.collectedAmount - (s.enforcementCost + s.legalFee +
          s.filingFee + s.disputeCost)) ∧
      (s.settlementOffer - netRecoveryOf s.collectedAmount
          (totalCostOf s.enforcementCost s.legalFee s.filingFee
            s.disputeCost) =
        s.settlementOffer - s.collectedAmount +
          (s.enforcementCost + s.legalFee + s.filingFee +
            s.disputeCost))) ∧
    (0 < recognitionGap s ↔ s.recognisedClaim < s.formalClaim) ∧
    (0 < collectionShortfall s ↔
      s.collectedAmount < s.judgmentAmount) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hcollateral hassets hlimitation happeal hreserve
    have hjoint := (joint_legal_route s).1 hcollateral hassets
      hlimitation happeal hreserve
    refine ⟨hjoint.1, hjoint.2.2.2.2.1, hjoint.2.2.1,
      hjoint.2.2.2.1, hjoint.2.2.2.2.2.1, rfl,
      hjoint.2.2.2.2.2.2, (settlement_vs_enforcement s).1⟩
  · exact (recognition_and_documentation s).2.1
  · exact (judgment_collection_shortfall s).2.1

#print axioms LegalContractEnforceabilityFramework.legal_contract_enforceability_framework

/-- **NEGATIVE: recognition gap.** Formal claim `1000` with recognised `800` leaves
a gap of `200` and ratio `4 / 5`; recognised `0` leaves the whole `1000`
unrecognised. -/
theorem recognition_gap_NEGATIVE :
    ((1000 : ℝ) - 800 = 200) ∧ ((800 : ℝ) / 1000 = 4 / 5) ∧
    ((1000 : ℝ) - 0 = 1000) ∧ ((900 : ℝ) - 800 = 100) ∧
    (∀ (formal : ℝ), ∀ (recognised : ℝ), recognised < formal →
      0 < formal - recognised) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro formal recognised hrecognised
  linarith

#print axioms LegalContractEnforceabilityFramework.recognition_gap_NEGATIVE

/-- **NEGATIVE: collateral and priority shortfall.** Secured claim `600` against
collateral `450` leaves surplus `-150`; assets `500` behind senior claims `200`
leave residual `-300` against the secured claim. -/
theorem collateral_and_priority_shortfall_NEGATIVE :
    ((450 : ℝ) - 600 = -150) ∧ ((450 : ℝ) / 600 = 3 / 4) ∧
    ((500 : ℝ) - 200 - 600 = -300) ∧ ((200 : ℝ) + 600 = 800) ∧
    (¬ ((600 : ℝ) ≤ 450)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

#print axioms LegalContractEnforceabilityFramework.collateral_and_priority_shortfall_NEGATIVE

/-- **NEGATIVE: enforcement costs exceed recovery.** Collected `100` against total
cost `130` leaves net recovery `-30`, below a settlement offer of `90`. -/
theorem enforcement_costs_exceed_recovery_NEGATIVE :
    (totalCostOf 60 40 10 20 = 130) ∧
    (netRecoveryOf 100 (totalCostOf 60 40 10 20) = -30) ∧
    ((90 : ℝ) - (-30) = 120) ∧
    (netRecoveryOf 100 130 < 90) ∧
    (∀ (collected : ℝ), ∀ (cost : ℝ), collected < cost →
      netRecoveryOf collected cost < 0) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · norm_num [totalCostOf]
  · norm_num [netRecoveryOf, totalCostOf]
  · norm_num [netRecoveryOf]
  · intro collected cost hcost
    unfold netRecoveryOf
    linarith

#print axioms LegalContractEnforceabilityFramework.enforcement_costs_exceed_recovery_NEGATIVE

/-- **NEGATIVE: limitation and appeal expired.** Limitation period `6` with elapsed
`7` leaves remaining `-1`; appeal window `30` with elapsed `45` leaves `-15`. -/
theorem limitation_and_appeal_expired_NEGATIVE :
    (remainingOf 6 7 = -1) ∧ (remainingOf 30 45 = -15) ∧
    (remainingOf 6 6 = 0) ∧ (remainingOf 6 2 = 4) ∧
    (∀ (window : ℝ), ∀ (elapsed : ℝ), window < elapsed →
      remainingOf window elapsed < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [remainingOf]
  · norm_num [remainingOf]
  · norm_num [remainingOf]
  · norm_num [remainingOf]
  · intro window elapsed hwindow
    unfold remainingOf
    linarith

#print axioms LegalContractEnforceabilityFramework.limitation_and_appeal_expired_NEGATIVE

/-- **Cited landed legs.** Formed contracts carrying both consents, no
self-acceptance, no third-party or mismatched formation, and enforceable terms;
total duties equal to total rights and no recognition, no duty; priority totals,
class-by-class bounds, equal priority and pro-rata totals, and the two worked
examples; paid items admissible, final and unreversed, and reversed items
unpaid. -/
theorem cited_legal_legs :
    (∀ {P : Type*} {K : Type*} [DecidableEq P]
      {o : ContractFormation.Offer P K}
      {a : ContractFormation.Acceptance P K},
      ContractFormation.Forms o a →
      (o.proposer = o.terms.payer ∧
        a.acceptor = o.terms.payee) ∨
        (o.proposer = o.terms.payee ∧
          a.acceptor = o.terms.payer)) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq P]
      {o : ContractFormation.Offer P K}
      {a : ContractFormation.Acceptance P K},
      ContractFormation.Forms o a → a.acceptor ≠ o.proposer) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq P]
      {o : ContractFormation.Offer P K}
      {a : ContractFormation.Acceptance P K},
      a.acceptor ≠ o.terms.payer → a.acceptor ≠ o.terms.payee →
      ¬ ContractFormation.Forms o a) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq P]
      {o : ContractFormation.Offer P K}
      {a : ContractFormation.Acceptance P K},
      a.terms ≠ o.terms → ¬ ContractFormation.Forms o a) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq P]
      {o : ContractFormation.Offer P K}
      {a : ContractFormation.Acceptance P K},
      ContractFormation.Forms o a →
      ContractFormation.Enforceable o.terms ∧
        ContractFormation.Enforceable a.terms) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq K] [DecidableEq P]
      [Fintype P] (os : List (EscPrimitives.Obligation P)),
      ∑ p, RightsObligations.duty os p =
        ∑ p, RightsObligations.right os p) ∧
    (∀ {P : Type*} {K : Type*} [DecidableEq K]
      (cs : List (EscPrimitives.Contract P K))
      (h : List (EscPrimitives.Event K)),
      RightsObligations.book cs h ∅ = []) ∧
    (∀ (Ps : List ℝ) (r : ℝ), 0 ≤ r → (∀ P ∈ Ps, 0 ≤ P) →
      (PriorityWaterfall.pay Ps r).sum = min r Ps.sum) ∧
    (∀ (Ps : List ℝ) (r : ℝ),
      List.Forall₂ (· ≤ ·) (PriorityWaterfall.pay Ps r) Ps) ∧
    (∀ (Ps : List ℝ) (r : ℝ), 0 ≤ r → (∀ P ∈ Ps, 0 ≤ P) →
      0 < Ps.sum →
      (PriorityWaterfall.pay Ps r).sum =
        (PriorityWaterfall.prorata Ps r).sum) ∧
    (PriorityWaterfall.pay [6, 6] 6 = [6, 0]) ∧
    (PriorityWaterfall.prorata [6, 6] 6 = [3, 3]) ∧
    (∀ {adm : ℕ → Prop} {upholds : ℕ → Prop}
      {closed : ℕ → Prop} {s : DisputeFinality.St},
      DisputeFinality.Reach adm upholds closed s → ∀ {i : ℕ},
      i ∈ s.paid → adm i ∧ i ∈ s.fin ∧ i ∉ s.rev) ∧
    (∀ {adm : ℕ → Prop} {upholds : ℕ → Prop}
      {closed : ℕ → Prop} {s : DisputeFinality.St},
      DisputeFinality.Reach adm upholds closed s → ∀ {i : ℕ},
      i ∈ s.rev → i ∉ s.paid) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P K _dec o a hforms
    exact @ContractFormation.forms_both_consent P K _dec o a hforms
  · intro P K _dec o a hforms
    exact @ContractFormation.no_self_acceptance P K _dec o a hforms
  · intro P K _dec o a hpayer hpayee
    exact @ContractFormation.third_party_no_form P K _dec o a hpayer
      hpayee
  · intro P K _dec o a hterms
    exact @ContractFormation.mismatch_no_form P K _dec o a hterms
  · intro P K _dec o a hforms
    exact @ContractFormation.forms_enforceable P K _dec o a hforms
  · intro P K _decK _decP _fin os
    exact @RightsObligations.duty_eq_right P K _decK _decP _fin os
  · intro P K _decK cs h
    exact @RightsObligations.no_recognition_no_duty P K _decK cs h
  · intro Ps r hr hP
    exact PriorityWaterfall.total_priority Ps r hr hP
  · intro Ps r
    exact PriorityWaterfall.pay_le Ps r
  · intro Ps r hr hP hpos
    exact PriorityWaterfall.same_total Ps r hr hP hpos
  · exact PriorityWaterfall.example_priority
  · exact PriorityWaterfall.example_prorata
  · intro adm upholds closed s hreach i hpaid
    exact @DisputeFinality.paid_final adm upholds closed s hreach i
      hpaid
  · intro adm upholds closed s hreach i hrev
    exact @DisputeFinality.reversed_unpaid adm upholds closed s
      hreach i hrev

#print axioms LegalContractEnforceabilityFramework.cited_legal_legs

/-- **Concrete witness.** Formal claim `1000`, recognised `800`, documented `900`,
secured `600`, collateral `750`, debtor assets `900`, senior claims `200`;
recognition gap `200`, unsecured part `400`, collateral surplus `150`, residual
assets `100`, collection shortfall `80`, total cost `140`, net recovery `580`,
settlement gap `70`, escrow unreleased `60`, limitation remaining `4`, appeal
remaining `20`, cover surplus `100`, reserve surplus `20`. -/
theorem witness_concrete :
    (recognitionGap witnessSystem = 200) ∧
    (witnessSystem.formalClaim - witnessSystem.documentedClaim =
      100) ∧
    (witnessSystem.formalClaim - witnessSystem.securedClaim =
      400) ∧
    (witnessSystem.collateralValue - witnessSystem.securedClaim =
      150) ∧
    (witnessSystem.debtorAssets - witnessSystem.seniorClaims -
      witnessSystem.securedClaim = 100) ∧
    (collectionShortfall witnessSystem = 80) ∧
    (totalCostOf witnessSystem.enforcementCost
      witnessSystem.legalFee witnessSystem.filingFee
      witnessSystem.disputeCost = 140) ∧
    (netRecoveryOf witnessSystem.collectedAmount
      (totalCostOf witnessSystem.enforcementCost
        witnessSystem.legalFee witnessSystem.filingFee
        witnessSystem.disputeCost) = 580) ∧
    (witnessSystem.settlementOffer -
      netRecoveryOf witnessSystem.collectedAmount
        (totalCostOf witnessSystem.enforcementCost
          witnessSystem.legalFee witnessSystem.filingFee
          witnessSystem.disputeCost) = 70) ∧
    (escrowUnreleased witnessSystem = 60) ∧
    (limitationRemaining witnessSystem = 4) ∧
    (remainingOf witnessSystem.appealWindow
      witnessSystem.appealElapsed = 20) ∧
    (coverSurplusOf witnessSystem.debtorAssets
      witnessSystem.guaranteeAmount witnessSystem.formalClaim =
      100) ∧
    (witnessSystem.guarantorAssets -
      witnessSystem.guaranteeAmount = 300) ∧
    (witnessSystem.reserveHeld - witnessSystem.reserveRequired =
      20) ∧
    (ratioOf witnessSystem.recognisedClaim
      witnessSystem.formalClaim = 4 / 5) ∧
    (ratioOf witnessSystem.collectedAmount
      witnessSystem.judgmentAmount = 9 / 10) ∧
    (ratioOf witnessSystem.escrowReleased
      witnessSystem.escrowHeld = 4 / 5) ∧
    (witnessSystem.securedClaim + witnessSystem.seniorClaims =
      800) ∧
    (witnessSystem.judgmentAmount - witnessSystem.settlementOffer =
      150) ∧
    (witnessSystem.formalClaim - witnessSystem.recognisedClaim =
      200) ∧
    (witnessSystem.collectedAmount -
      witnessSystem.settlementOffer = 70) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [recognitionGap,
      collectionShortfall, escrowUnreleased, limitationRemaining,
      remainingOf, coverSurplusOf, netRecoveryOf, totalCostOf,
      ratioOf, differenceOf, witnessSystem]

#print axioms LegalContractEnforceabilityFramework.witness_concrete

end

end LegalContractEnforceabilityFramework
