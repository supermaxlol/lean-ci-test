import EvidenceInterface

/-! Stage 539 (draft): quorums that cannot contradict each other.

Stage 532 accepts an event when at least `k` of `n` attesters say yes. Here attesters may also say no, and the
event is rejected when at least `k` say no. An attester who says both is an equivocator.

(i) `no_contradiction`: if fewer than `f` attesters equivocate and `n + f < 2k`, the event is never both accepted
    and rejected. With no equivocators this is `n < 2k`, i.e. `n ≤ 2k − 1`.
(ii) `decides`: if every attester says yes or no and `n ≥ 2k − 1`, the event is accepted or rejected.
(iii) `exact_quorum`: with `n = 2k − 1`, no equivocators and everyone voting, exactly one of the two happens.
(iv) `contradiction_possible`: if `2k ≤ n`, a split of the reports accepts and rejects at once.

Note: consistency needs `n ≤ 2k − 1` and a decision needs `n ≥ 2k − 1`; both hold only at `n = 2k − 1`.

Status: PROVED counting facts. Payment by stake and slash is stage 541 (`StakeSlash`): truthful
reporting is an equilibrium, but so is coordinated false reporting. Independence of attesters is OUT OF SCOPE (an
institutional matter; see `EVIDENCE_MAPPING.md`). -/
noncomputable section
open scoped Classical

namespace QuorumConsistency

variable {A : Type*} [Fintype A]

/-- Attesters saying yes and saying no. -/
def Y (y : A → Bool) : Finset A := Finset.univ.filter fun a => y a = true
def N (no : A → Bool) : Finset A := Finset.univ.filter fun a => no a = true

/-- (i) Few equivocators and `n + f < 2k`: never accepted and rejected together. -/
theorem no_contradiction {k f : ℕ} {y no : A → Bool}
    (heq : (Y y ∩ N no).card ≤ f) (hk : Fintype.card A + f < 2 * k) :
    ¬ (k ≤ (Y y).card ∧ k ≤ (N no).card) := by
  rintro ⟨h1, h2⟩
  have hu := Finset.card_union_add_card_inter (Y y) (N no)
  have hle := Finset.card_le_univ (Y y ∪ N no)
  omega

/-- (ii) Everyone votes and `n ≥ 2k − 1`: some decision is reached. -/
theorem decides {k : ℕ} {y no : A → Bool} (hall : ∀ a, y a = true ∨ no a = true)
    (hk : 2 * k ≤ Fintype.card A + 1) : k ≤ (Y y).card ∨ k ≤ (N no).card := by
  have hcov : Y y ∪ N no = Finset.univ := by
    ext a; simp only [Y, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall a
  have hu := Finset.card_union_le (Y y) (N no)
  rw [hcov, Finset.card_univ] at hu
  omega

/-- (iii) At `n = 2k − 1`, honest full voting gives exactly one decision. -/
theorem exact_quorum {k : ℕ} {y no : A → Bool} (hall : ∀ a, y a = true ∨ no a = true)
    (hhon : Y y ∩ N no = ∅) (hn : Fintype.card A + 1 = 2 * k) :
    (k ≤ (Y y).card ∨ k ≤ (N no).card) ∧ ¬ (k ≤ (Y y).card ∧ k ≤ (N no).card) :=
  ⟨decides hall hn.ge, no_contradiction (f := 0) (by rw [hhon]; rfl) (by omega)⟩

/-- (iv) With `2k ≤ n` and no equivocation, some honest split accepts and rejects. -/
theorem contradiction_possible {k : ℕ} (hk : 2 * k ≤ Fintype.card A) :
    ∃ y no : A → Bool, Y y ∩ N no = ∅ ∧ k ≤ (Y y).card ∧ k ≤ (N no).card := by
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A)) (n := k)
    (by rw [Finset.card_univ]; omega)
  refine ⟨fun a => decide (a ∈ T), fun a => decide (a ∉ T), ?_, ?_, ?_⟩
  · ext a; simp [Y, N]
  · have e : Y (fun a => decide (a ∈ T)) = T := by ext a; simp [Y]
    rw [e, hTc]
  · have e : N (fun a => decide (a ∉ T)) = Finset.univ \ T := by ext a; simp [N]
    rw [e, Finset.card_sdiff_of_subset hTs, Finset.card_univ, hTc]
    omega

end QuorumConsistency

end

#print axioms QuorumConsistency.no_contradiction
#print axioms QuorumConsistency.decides
#print axioms QuorumConsistency.exact_quorum
#print axioms QuorumConsistency.contradiction_possible
