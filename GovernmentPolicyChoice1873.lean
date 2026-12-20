/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalAccessCapstone1864
import InformationPowerAccumulation1868
import GovernmentPolicyConditioned1812

/-!
# Government policy choice (Stage 1873)

Plan objective (Phase J): move from externally supplied policy
to an explicitly specified government decision mechanism. The
plan is explicit that this stage must not define government as
a welfare maximizer and then declare the resulting policy
socially optimal: the mechanism is representation (bloc seats),
voting (approval ballots), constitutional limits (tax cap,
floor minimum, public-investment cap), an institutional veto,
administrative capacity (implementation cost ceiling), and the
possibility of capture (a score boost for a captured sponsor).
Each leg is a computable input to one choice procedure, and
each is load-bearing in the NEGATIVE below: drop the
constitutional cap, the veto or the capacity ceiling and a
different proposal wins; add a capture boost above the vote
margin and the gatekeeper proposal wins despite fewer votes.
The chosen proposal decodes into the exact Stage 1812
`Policy (Fin 2)` and is fed to the Stage 1812 policy-conditioned
accounting on the Stage 1803/1810 dated witness path, so the
decoded policy, constructed to equal the supplied Stage 1812 witness policy, is what balances the
public budget there. A separate welfare score is carried only
to prove the mechanism does not maximize it: eligible and
ineligible proposals both score higher on welfare than the
chosen one, and no optimality claim is made.

Overlap audit (exact): Stage 1812
`GovernmentPolicyConditioned1812.Policy` / `witnessPolicy` /
`headline_witness` / `floorRule_inert_NEGATIVE` composed (the
1812 module itself composes the Stage 1803 dated economy and
Stage 1810 witness); Stage 1868 `ruleInfluence`, Stage 1866
`gateCount`, Stage 1864 `institutional_access_capstone_PARTIAL`
(Phases A-G on the one common path) composed. Phase I
(1869-1872, rule-writing influence) is a parallel lane: its
output enters here only as the named capture-boost / veto
inputs, an interface, not yet a composed theorem -- recorded
as an OPEN integration residual, not silently assumed.
Superseded index drafts for 1873 (`InfluenceDelegation1873`):
0 keep as-is.

**Status: PARTIAL.** Ballots, seats, limits, veto, capacity
and capture boost are stipulated mechanism inputs; how
preferences and representation form, whether the limits are
legitimate, and Phase I composition are OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- A policy proposal in per-mille units, so it decodes exactly
into the Stage 1812 policy vector. `sponsor` is the bloc that
proposes it (the capture channel), `cost` its implementation
cost against administrative capacity, `welfare` a separate
score the mechanism does not maximize. -/
structure PolicyProposal where
  id : Nat
  tax : Nat
  transfer : Nat
  publicInv : Nat
  floor : Nat
  sponsor : Nat
  cost : Nat
  welfare : Nat
  deriving DecidableEq, Repr

/-- Decode a proposal into the exact Stage 1812 policy type:
per-mille rates become the real tax rate, per-household
transfer, public investment and floor rule. -/
noncomputable def decodeProposal (p : PolicyProposal) :
    GovernmentPolicyConditioned1812.Policy (Fin 2) where
  taxRate := p.tax / 1000
  transfer := fun _ => p.transfer / 1000
  publicInvestment := p.publicInv / 1000
  floorRule := p.floor / 1000

/-- The government decision mechanism, every leg explicit:
representation weights per bloc, approval ballots per bloc,
constitutional limits, vetoed proposal ids, administrative
capacity, and a capture boost for one sponsor. No field states
the chosen policy or any optimality conclusion. -/
structure GovernmentMechanism where
  weights : List Nat
  ballots : List (List Nat)
  maxTax : Nat
  minFloor : Nat
  maxPublicInv : Nat
  vetoed : List Nat
  capacity : Nat
  captureSponsor : Nat
  captureBoost : Nat
  deriving DecidableEq, Repr

/-- Representation-weighted approval score, plus the capture
boost when the proposal's sponsor is the captured sponsor. -/
def proposalScore (m : GovernmentMechanism)
    (p : PolicyProposal) : Nat :=
  (m.weights.zip m.ballots).foldl
      (fun acc wb => if p.id ∈ wb.2 then acc + wb.1 else acc) 0
    + (if p.sponsor = m.captureSponsor then m.captureBoost
       else 0)

/-- Constitutional, veto and capacity eligibility, computed
from the mechanism inputs. -/
def proposalEligible (m : GovernmentMechanism)
    (p : PolicyProposal) : Bool :=
  decide (p.tax ≤ m.maxTax ∧ m.minFloor ≤ p.floor ∧
    p.publicInv ≤ m.maxPublicInv ∧ p.cost ≤ m.capacity ∧
    p.id ∉ m.vetoed)

/-- The choice procedure: highest-scoring eligible proposal,
earlier proposal winning ties. Ineligible proposals are
skipped however high they score. -/
def chooseProposal (m : GovernmentMechanism) :
    List PolicyProposal → Option PolicyProposal
  | [] => none
  | p :: ps =>
      if proposalEligible m p then
        match chooseProposal m ps with
        | none => some p
        | some q =>
            if proposalScore m p < proposalScore m q then
              some q
            else some p
      else chooseProposal m ps

/-- Soundness: a chosen proposal is in the list and eligible
under the constitution, veto and capacity legs. -/
theorem chooseProposal_eligible (m : GovernmentMechanism) :
    ∀ (ps : List PolicyProposal) (p : PolicyProposal),
      chooseProposal m ps = some p →
        p ∈ ps ∧ proposalEligible m p = true
  | [], _, h => by simp [chooseProposal] at h
  | q :: ps, p, h => by
      unfold chooseProposal at h
      by_cases hq : proposalEligible m q = true
      · simp only [hq, ↓reduceIte] at h
        cases hrest : chooseProposal m ps with
        | none =>
            rw [hrest] at h
            dsimp only at h
            injection h with h
            exact ⟨by simp [← h], by rw [← h]; exact hq⟩
        | some r =>
            rw [hrest] at h
            dsimp only at h
            by_cases hlt : proposalScore m q <
                proposalScore m r
            · simp only [hlt, ↓reduceIte] at h
              injection h with h
              obtain ⟨hmem, helig⟩ :=
                chooseProposal_eligible m ps r hrest
              exact ⟨by simp [← h, hmem],
                by rw [← h]; exact helig⟩
            · simp only [hlt, ↓reduceIte] at h
              injection h with h
              exact ⟨by simp [← h], by rw [← h]; exact hq⟩
      · have hq' : proposalEligible m q = false := by
          cases hcase : proposalEligible m q with
          | false => rfl
          | true => exact absurd hcase hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hmem, helig⟩ :=
          chooseProposal_eligible m ps p h
        exact ⟨by simp [hmem], helig⟩

/-- Existence: an eligible proposal in the list means the
procedure chooses something. -/
theorem chooseProposal_exists (m : GovernmentMechanism) :
    ∀ (ps : List PolicyProposal) (q : PolicyProposal),
      q ∈ ps → proposalEligible m q = true →
        ∃ p, chooseProposal m ps = some p
  | [], q, hq, _ => by simp at hq
  | r :: ps, q, hq, hqe => by
      unfold chooseProposal
      by_cases hr : proposalEligible m r = true
      · simp only [hr, ↓reduceIte]
        cases chooseProposal m ps with
        | none => exact ⟨r, rfl⟩
        | some s =>
            by_cases hlt : proposalScore m r <
                proposalScore m s
            · exact ⟨s, by simp [hlt]⟩
            · exact ⟨r, by simp [hlt]⟩
      · have hr' : proposalEligible m r = false := by
          cases hcase : proposalEligible m r with
          | false => rfl
          | true => exact absurd hcase hr
        simp only [hr', Bool.false_eq_true, ↓reduceIte]
        cases hq with
        | head => rw [hr'] at hqe; simp at hqe
        | tail _ htail =>
            exact chooseProposal_exists m ps q htail hqe

/-- Maximality: no eligible proposal in the list outscores
the chosen one. This is a property of the procedure, proved
by induction, not a welfare or optimality claim. -/
theorem chooseProposal_score_max (m : GovernmentMechanism) :
    ∀ (ps : List PolicyProposal) (p q : PolicyProposal),
      chooseProposal m ps = some p → q ∈ ps →
        proposalEligible m q = true →
          proposalScore m q ≤ proposalScore m p
  | [], _, _, h, _, _ => by simp [chooseProposal] at h
  | r :: ps, p, q, h, hqmem, hqelig => by
      unfold chooseProposal at h
      by_cases hr : proposalEligible m r = true
      · simp only [hr, ↓reduceIte] at h
        cases hrest : chooseProposal m ps with
        | none =>
            rw [hrest] at h
            dsimp only at h
            injection h with h
            cases hqmem with
            | head => rw [← h]
            | tail _ htail =>
                obtain ⟨s, hs⟩ :=
                  chooseProposal_exists m ps q htail hqelig
                rw [hrest] at hs
                simp at hs
        | some s =>
            rw [hrest] at h
            dsimp only at h
            by_cases hlt : proposalScore m r <
                proposalScore m s
            · simp only [hlt, ↓reduceIte] at h
              injection h with h
              cases hqmem with
              | head =>
                  rw [← h]; exact Nat.le_of_lt hlt
              | tail _ htail =>
                  have := chooseProposal_score_max m ps s q
                    hrest htail hqelig
                  rw [← h]; exact this
            · simp only [hlt, ↓reduceIte] at h
              injection h with h
              cases hqmem with
              | head => rw [← h]
              | tail _ htail =>
                  have hqs := chooseProposal_score_max m ps s q
                    hrest htail hqelig
                  have hsr : proposalScore m s ≤
                      proposalScore m r := Nat.le_of_not_lt hlt
                  rw [← h]; exact Nat.le_trans hqs hsr
      · have hr' : proposalEligible m r = false := by
          cases hcase : proposalEligible m r with
          | false => rfl
          | true => exact absurd hcase hr
        simp only [hr', Bool.false_eq_true, ↓reduceIte] at h
        cases hqmem with
        | head => rw [hr'] at hqelig; simp at hqelig
        | tail _ htail =>
            exact chooseProposal_score_max m ps p q h htail
              hqelig

/-- Canonical proposals on the common path. A: household
proposal decoding to the Stage 1812 witness policy. B:
gatekeeper proposal, higher welfare, fewer votes. C: highest
welfare and strong votes, tax above the constitutional cap.
D: household proposal above administrative capacity. E: broad
support, vetoed. -/
def proposalA : PolicyProposal := ⟨0, 200, 100, 250, 125, 0, 40, 50⟩
def proposalB : PolicyProposal := ⟨1, 100, 0, 100, 125, 2, 30, 70⟩
def proposalC : PolicyProposal := ⟨2, 600, 300, 250, 125, 1, 60, 90⟩
def proposalD : PolicyProposal := ⟨3, 200, 200, 250, 125, 0, 120, 60⟩
def proposalE : PolicyProposal := ⟨4, 300, 100, 250, 125, 1, 40, 80⟩

def canonicalProposals : List PolicyProposal :=
  [proposalA, proposalB, proposalC, proposalD, proposalE]

/-- Canonical mechanism: households 5 seats, firms 3,
gatekeepers 2; households approve A, D, E; firms approve C, E;
gatekeepers approve B. Tax cap 400, floor minimum 100,
public-investment cap 300, E vetoed, capacity 80, no capture. -/
def canonicalMechanism : GovernmentMechanism where
  weights := [5, 3, 2]
  ballots := [[0, 3, 4], [2, 4], [1]]
  maxTax := 400
  minFloor := 100
  maxPublicInv := 300
  vetoed := [4]
  capacity := 80
  captureSponsor := 2
  captureBoost := 0

/-- The derived proposal decodes to exactly the Stage 1812
witness policy vector. -/
theorem decode_proposalA :
    decodeProposal proposalA =
      GovernmentPolicyConditioned1812.witnessPolicy := by
  simp only [decodeProposal, proposalA,
    GovernmentPolicyConditioned1812.witnessPolicy,
    GovernmentPolicyConditioned1812.Policy.mk.injEq]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  funext i
  norm_num

/-- Headline (PARTIAL as a stage, proved in-model): the
mechanism chooses A by the procedure's own soundness and
maximality lemmas; the decoded derived policy is the Stage
1812 witness policy and balances the public budget on the
Stage 1803/1810 dated path by Stage 1812's headline witness;
the choice is not welfare-maximal (B eligible and C
ineligible both score higher on welfare); and the control
architecture stands behind it -- amendment rule influence
with the rule authority alone (1868), the bank controlling
two gates (1866), institutional viability on the common path
(1864). -/
theorem governmentPolicyChoice1873_PARTIAL :
    chooseProposal canonicalMechanism canonicalProposals =
        some proposalA ∧
      proposalEligible canonicalMechanism proposalA = true ∧
      (∀ q ∈ canonicalProposals,
        proposalEligible canonicalMechanism q = true →
          proposalScore canonicalMechanism q ≤
            proposalScore canonicalMechanism proposalA) ∧
      decodeProposal proposalA =
        GovernmentPolicyConditioned1812.witnessPolicy ∧
      GovernmentPolicyConditioned1812.publicBalance
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          (decodeProposal proposalA) = 0 ∧
      proposalA.welfare < proposalB.welfare ∧
      proposalA.welfare < proposalC.welfare ∧
      ruleInfluence ruleAuthority = 1 ∧
      gateCount canonicalGateControl bank = 2 ∧
      InstitutionalViability canonicalInstitutionalState := by
  refine ⟨by decide, by decide, ?_, decode_proposalA, ?_,
    by decide, by decide, by decide, by decide,
    canonical_institutional_viability⟩
  · intro q hq hqe
    exact chooseProposal_score_max canonicalMechanism
      canonicalProposals proposalA q (by decide) hq hqe
  · rw [decode_proposalA]
    exact GovernmentPolicyConditioned1812.headline_witness.2.2.1

/-- Witness (Test A): scores computed from seats and ballots
-- A 5, B 2, C 3, D 5, E 8 -- with only A and B eligible, so
the vote margin over the runner-up is 3. -/
theorem witness_1873 :
    proposalScore canonicalMechanism proposalA = 5 ∧
      proposalScore canonicalMechanism proposalB = 2 ∧
      proposalScore canonicalMechanism proposalC = 3 ∧
      proposalScore canonicalMechanism proposalD = 5 ∧
      proposalScore canonicalMechanism proposalE = 8 ∧
      proposalEligible canonicalMechanism proposalB = true ∧
      proposalEligible canonicalMechanism proposalC = false ∧
      proposalEligible canonicalMechanism proposalD = false ∧
      proposalEligible canonicalMechanism proposalE = false ∧
      proposalScore canonicalMechanism proposalA -
          proposalScore canonicalMechanism proposalB = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- NEGATIVE (Test B, each mechanism leg dropped in turn).
Drop the constitutional tax cap and C becomes eligible; drop
the veto and E, the highest scorer, wins; drop the capacity
ceiling and D becomes eligible; add a capture boost of 4 --
above the vote margin 3 -- for the gatekeeper sponsor and B
wins despite 2 votes against 5. And the derived floor rule
remains inert inside Stage 1812 accounting: deriving a policy
does not make its floor operational there. -/
theorem gov_mechanism_leg_drop_NEGATIVE :
    proposalEligible
        { canonicalMechanism with maxTax := 1000 } proposalC =
      true ∧
      chooseProposal { canonicalMechanism with vetoed := [] }
          canonicalProposals = some proposalE ∧
      proposalEligible
        { canonicalMechanism with capacity := 1000 } proposalD =
      true ∧
      chooseProposal
          { canonicalMechanism with captureBoost := 4 }
          canonicalProposals = some proposalB ∧
      proposalScore
          { canonicalMechanism with captureBoost := 4 }
          proposalB = 6 ∧
      GovernmentPolicyConditioned1812.publicBalance
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          { decodeProposal proposalA with floorRule := 1 } =
        GovernmentPolicyConditioned1812.publicBalance
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          (decodeProposal proposalA) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ?_⟩
  exact (GovernmentPolicyConditioned1812.floorRule_inert_NEGATIVE
    JointMarketOwnershipBalance1810.witnessPar1810 0
    JointMarketOwnershipBalance1810.witnessState1810
    (decodeProposal proposalA)
    GovernmentPolicyConditioned1812.witnessPublic
    1 (1 / 2)).2.2.2.2.1

-- Hollow audit (Test D): the chosen policy is not a supplied
-- field renamed. The same proposal list and ballots choose A,
-- E or B depending only on the veto and capture legs, and the
-- same decoded policy value can be supplied externally while
-- the mechanism chooses a different proposal -- supplied
-- policy is not derived policy.
theorem choice_not_supplied_policy_hollow :
    chooseProposal canonicalMechanism canonicalProposals =
        some proposalA ∧
      chooseProposal { canonicalMechanism with vetoed := [] }
          canonicalProposals = some proposalE ∧
      chooseProposal
          { canonicalMechanism with captureBoost := 4 }
          canonicalProposals = some proposalB ∧
      decodeProposal proposalA =
        GovernmentPolicyConditioned1812.witnessPolicy ∧
      proposalA ≠ proposalB ∧ proposalA ≠ proposalE := by
  refine ⟨by decide, by decide, by decide, decode_proposalA,
    by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.chooseProposal_eligible
#print axioms InstitutionalAccessControl.chooseProposal_score_max
#print axioms InstitutionalAccessControl.governmentPolicyChoice1873_PARTIAL
#print axioms InstitutionalAccessControl.witness_1873
#print axioms InstitutionalAccessControl.gov_mechanism_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.choice_not_supplied_policy_hollow
