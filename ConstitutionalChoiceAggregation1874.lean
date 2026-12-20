/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernmentPolicyChoice1873

/-!
# Constitutional choice aggregation (Stage 1874)

Plan objective (Phase J): define how competing preferences
and institutional constraints determine public decisions.
Stage 1873 approval voting is refined to ranked preferences:
each bloc ranks proposals, representation weights multiply
Borda points, and the constitutional / veto / capacity
eligibility of Stage 1873 filters the candidate set before
aggregation. The winner is therefore determined jointly by
preferences and constraints, and each side is load-bearing:
the unconstrained Borda winner is the vetoed proposal E, the
constrained winner is A; and lower-ranked preferences matter,
since changing only second preferences flips the winner
between two eligible proposals with identical first places.

Honest boundary: aggregation is not a consistent social
preference. A concrete three-bloc profile cycles pairwise
(A beats B, B beats C, C beats A by weighted majority), so no
claim is made that the Borda winner is majority-preferred to
every rival, and Arrow-style impossibility / agenda control
remain OPEN. The Borda rule itself is a stipulated
constitutional choice, not derived or legitimated here.

Overlap audit (exact): Stage 1873 `PolicyProposal`,
`canonicalProposals`, `proposalEligible`, `canonicalMechanism`,
`chooseProposal_score_max` composed; eligibility is reused,
not redefined. Repo social-choice modules (allocation vote /
belief aggregation) concern different ontologies (supplied
allocations, beliefs) and are bridged by subject only, not
imported or identified. Superseded index draft for 1874:
0 keep as-is.

**Status: PARTIAL.** Rankings and weights stipulated;
preference formation, strategic voting, agenda setting and
legitimacy of the aggregation rule OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- Borda points for one proposal from one ranking: proposals
ranked earlier score more; unranked proposals score zero.
Points are position from the end of the ranking. -/
def bordaPoints (ranking : List Nat) (id : Nat) : Nat :=
  match ranking with
  | [] => 0
  | x :: xs =>
      if x = id then xs.length + 1 else bordaPoints xs id

/-- Representation-weighted Borda score over all blocs. -/
def bordaScore (weights : List Nat)
    (rankings : List (List Nat)) (p : PolicyProposal) : Nat :=
  (weights.zip rankings).foldl
    (fun acc wr => acc + wr.1 * bordaPoints wr.2 p.id) 0

/-- Constrained aggregation: highest Borda score among
Stage-1873-eligible proposals, earlier winning ties. The
constraint filter is the exact Stage 1873 eligibility. -/
def aggregateChoice (m : GovernmentMechanism)
    (rankings : List (List Nat)) :
    List PolicyProposal → Option PolicyProposal
  | [] => none
  | p :: ps =>
      if proposalEligible m p then
        match aggregateChoice m rankings ps with
        | none => some p
        | some q =>
            if bordaScore m.weights rankings p <
                bordaScore m.weights rankings q then
              some q
            else some p
      else aggregateChoice m rankings ps

/-- Soundness: the aggregated winner is eligible under the
constitutional, veto and capacity constraints. -/
theorem aggregateChoice_eligible (m : GovernmentMechanism)
    (rankings : List (List Nat)) :
    ∀ (ps : List PolicyProposal) (p : PolicyProposal),
      aggregateChoice m rankings ps = some p →
        p ∈ ps ∧ proposalEligible m p = true
  | [], _, h => by simp [aggregateChoice] at h
  | q :: ps, p, h => by
      unfold aggregateChoice at h
      by_cases hq : proposalEligible m q = true
      · simp only [hq, ↓reduceIte] at h
        cases hrest : aggregateChoice m rankings ps with
        | none =>
            rw [hrest] at h
            dsimp only at h
            injection h with h
            exact ⟨by simp [← h], by rw [← h]; exact hq⟩
        | some r =>
            rw [hrest] at h
            dsimp only at h
            by_cases hlt : bordaScore m.weights rankings q <
                bordaScore m.weights rankings r
            · simp only [hlt, ↓reduceIte] at h
              injection h with h
              obtain ⟨hmem, helig⟩ :=
                aggregateChoice_eligible m rankings ps r hrest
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
          aggregateChoice_eligible m rankings ps p h
        exact ⟨by simp [hmem], helig⟩

/-- Canonical rankings: households A > E > D > B > C, firms
C > E > A > B > D, gatekeepers B > E > C > A > D. -/
def canonicalRankings : List (List Nat) :=
  [[0, 4, 3, 1, 2], [2, 4, 0, 1, 3], [1, 4, 2, 0, 3]]

/-- Weighted pairwise majority: total seats of blocs ranking
`a` above `b`. -/
def pairwiseSupport (weights : List Nat)
    (rankings : List (List Nat)) (a b : Nat) : Nat :=
  (weights.zip rankings).foldl
    (fun acc wr =>
      if (wr.2.idxOf a) < (wr.2.idxOf b) then acc + wr.1
      else acc) 0

/-- Headline (PARTIAL as a stage, proved in-model): constrained
Borda aggregation over the canonical rankings chooses A, the
same derived proposal as Stage 1873 approval voting, with
eligibility by the soundness lemma; Borda scores are computed
from rankings and seats; and the constraint filter is
load-bearing because the vetoed E outscores A on Borda points
yet cannot win. -/
theorem constitutionalChoiceAggregation1874_PARTIAL :
    aggregateChoice canonicalMechanism canonicalRankings
        canonicalProposals = some proposalA ∧
      proposalEligible canonicalMechanism proposalA = true ∧
      bordaScore canonicalMechanism.weights canonicalRankings
          proposalA = 38 ∧
      bordaScore canonicalMechanism.weights canonicalRankings
          proposalB = 26 ∧
      bordaScore canonicalMechanism.weights canonicalRankings
          proposalE = 40 ∧
      bordaScore canonicalMechanism.weights canonicalRankings
          proposalA <
        bordaScore canonicalMechanism.weights canonicalRankings
          proposalE ∧
      proposalEligible canonicalMechanism proposalE = false ∧
      chooseProposal canonicalMechanism canonicalProposals =
        some proposalA := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Witness (Test A): dropping only the veto makes the Borda
winner E, so preferences plus constraints -- neither alone --
determine the public decision. -/
theorem witness_1874 :
    aggregateChoice { canonicalMechanism with vetoed := [] }
        canonicalRankings canonicalProposals =
      some proposalE ∧
      aggregateChoice canonicalMechanism canonicalRankings
          canonicalProposals = some proposalA ∧
      proposalEligible canonicalMechanism proposalA = true := by
  refine ⟨by decide, by decide,
    (aggregateChoice_eligible canonicalMechanism
      canonicalRankings canonicalProposals proposalA
      (by decide)).2⟩

/-- NEGATIVE (Test B, dropped assumption: acyclic majority
preference). Three equal blocs ranking A>B>C, B>C>A, C>A>B
cycle pairwise -- each proposal beats the next 2-to-1 -- so
weighted majority preference is not transitive and no
aggregation winner is majority-preferred to all rivals in
general. Aggregation determines a decision; it does not
manufacture a consistent social preference. -/
theorem majority_cycle_NEGATIVE :
    pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        0 1 = 2 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        1 0 = 1 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        1 2 = 2 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        2 1 = 1 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        2 0 = 2 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
        0 2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩

-- Hollow audit (Test D): the winner is not first preferences
-- renamed. Two profiles with identical first places for every
-- bloc (A, B, E) and equal-ish seats choose different winners
-- when only lower rankings move.
def hollowMechanism : GovernmentMechanism :=
  { canonicalMechanism with
    weights := [3, 2, 2]
    vetoed := [] }

theorem aggregation_not_first_place_hollow :
    aggregateChoice hollowMechanism
        [[0, 1, 4], [1, 0, 4], [4, 1, 0]]
        [proposalA, proposalB, proposalE] = some proposalB ∧
      aggregateChoice hollowMechanism
          [[0, 4, 1], [1, 4, 0], [4, 0, 1]]
          [proposalA, proposalB, proposalE] = some proposalE ∧
      bordaScore [3, 2, 2] [[0, 1, 4], [1, 0, 4], [4, 1, 0]]
          proposalB = 16 ∧
      bordaScore [3, 2, 2] [[0, 4, 1], [1, 4, 0], [4, 0, 1]]
          proposalE = 16 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.aggregateChoice_eligible
#print axioms InstitutionalAccessControl.constitutionalChoiceAggregation1874_PARTIAL
#print axioms InstitutionalAccessControl.witness_1874
#print axioms InstitutionalAccessControl.majority_cycle_NEGATIVE
#print axioms InstitutionalAccessControl.aggregation_not_first_place_hollow
