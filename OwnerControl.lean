import PoolVote

/-! Stage 496 (draft): shareholders vote on a project's risk.

A project chooses `a ∈ [0,1]`, paying `(1-a) A s + a B s` per unit in state `s`. Owner `h` holds
`u h ≥ 0` units and has other wealth `D h s > 0`. Votes are proportional to units held.

(i) `share_vote`: a choice that no rival defeats under one-share-one-vote exists, whatever the
    owners' beliefs.
(ii) `no_stake_no_vote`: an owner without units neither votes nor cares.
(iii) `wants_risk_iff`: an owner prefers some of `B` to pure `A` exactly when
      `Σ_s π_hs u_h (B s - A s) / (D_hs + u_h A s) > 0`, so the same project decision divides owners
      by their other wealth as well as by beliefs.
(iv) `majority_controls`: an owner holding more than half the units gets a choice at least as good
     for it as every rival.

Limits: the decision is taken after issue, and issue prices here do not anticipate it; payoffs are
affine in the decision; no managers, side payments or vote trading. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace OwnerControl

variable {Sx Hh : Type*} [Fintype Sx] [Fintype Hh]

/-- Owner's wealth under choice `a` is the pooling formula between the two extreme payoffs. -/
def wealth (D A : Sx → ℝ) (u : ℝ) (s : Sx) : ℝ := D s + u * A s

/-- Owner's value of choice `a`. -/
def value (p D A B : Sx → ℝ) (u a : ℝ) : ℝ :=
  ∑ s, p s * Real.log (D s + u * ((1 - a) * A s + a * B s))

theorem value_eq (p D A B : Sx → ℝ) (u a : ℝ) :
    value p D A B u a = PoolVote.V p (wealth D A u) (wealth D B u) a := by
  unfold value PoolVote.V PoolVote.after wealth
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2; ring

omit [Fintype Sx] in
theorem wealth_pos {D A : Sx → ℝ} (hD : ∀ s, 0 < D s) (hA : ∀ s, 0 ≤ A s) {u : ℝ} (hu : 0 ≤ u)
    (s : Sx) : 0 < wealth D A u s :=
  add_pos_of_pos_of_nonneg (hD s) (mul_nonneg hu (hA s))

/-- (i) One share, one vote. -/
theorem share_vote [Nonempty Hh] {p D : Hh → Sx → ℝ} (hp : ∀ h s, 0 ≤ p h s)
    (hD : ∀ h s, 0 < D h s) {A B : Sx → ℝ} (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s)
    {u : Hh → ℝ} (hu : ∀ h, 0 ≤ u h) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      ∑ k, u k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => value (p k) (D k) A B (u k) x ≤ value (p k) (D k) A B (u k) m), u k := by
  choose t ht hpk using fun h => PoolVote.peak_exists (p := p h)
    (wealth_pos (hD h) hA (hu h)) (wealth_pos (hD h) hB (hu h))
  obtain ⟨m, hm, hc, _⟩ := PoolVote.condorcet u t hu
    (fun h => PoolVote.V (p h) (wealth (D h) A (u h)) (wealth (D h) B (u h)))
    (fun h => PoolVote.V_concave (hp h) (wealth_pos (hD h) hA (hu h))
      (wealth_pos (hD h) hB (hu h))) ht hpk
  refine ⟨m, hm, fun x hx => ?_⟩
  simp only [value_eq]
  exact hc x hx

/-- (ii) Without units the decision is irrelevant to the owner. -/
theorem no_stake_no_vote (p D A B : Sx → ℝ) (a b : ℝ) :
    value p D A B 0 a = value p D A B 0 b := by
  unfold value; simp

/-- (iii) Who wants some of `B`. -/
theorem wants_risk_iff {p D A B : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hD : ∀ s, 0 < D s) (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) {u : ℝ} (hu : 0 ≤ u) :
    (∃ a ∈ Icc (0 : ℝ) 1, value p D A B u 0 < value p D A B u a) ↔
      0 < ∑ s, p s * (u * (B s - A s) / (D s + u * A s)) := by
  simp only [value_eq]
  rw [PoolVote.wants_pool_iff hp hp1 (wealth_pos hD hA hu) (wealth_pos hD hB hu), ← sub_pos]
  have e : ∑ s, p s * (wealth D B u s / wealth D A u s) - 1
      = ∑ s, p s * (u * (B s - A s) / (D s + u * A s)) := by
    rw [← hp1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := (wealth_pos hD hA hu s).ne'
    unfold wealth at h ⊢
    field_simp
    ring
  rw [e]

/-- (iv) A majority holder is never worse off under an undefeated choice. -/
theorem majority_controls {p D : Hh → Sx → ℝ} {A B : Sx → ℝ} {u : Hh → ℝ} (hu : ∀ h, 0 ≤ u h)
    {m x : ℝ} (hm : ∑ k, u k ≤ 2 * ∑ k ∈ Finset.univ.filter
      (fun k => value (p k) (D k) A B (u k) x ≤ value (p k) (D k) A B (u k) m), u k)
    {h : Hh} (hmaj : ∑ k, u k < 2 * u h) :
    value (p h) (D h) A B (u h) x ≤ value (p h) (D h) A B (u h) m := by
  by_contra hc
  have hsub : Finset.univ.filter
      (fun k => value (p k) (D k) A B (u k) x ≤ value (p k) (D k) A B (u k) m)
      ⊆ Finset.univ.erase h := fun k hk => by
    refine Finset.mem_erase.2 ⟨fun hkh => hc ?_, Finset.mem_univ k⟩
    rw [← hkh]; exact (Finset.mem_filter.1 hk).2
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hu k)
  have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ h)
  linarith

end OwnerControl

end

#print axioms OwnerControl.share_vote
#print axioms OwnerControl.no_stake_no_vote
#print axioms OwnerControl.wants_risk_iff
#print axioms OwnerControl.majority_controls
