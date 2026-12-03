import OverlapHeteroExistence

/-! Stage 698 (draft): every project failing in the same state (683's open item, excluded there by `hcov`).

683 (`FailureLoop`) and the period equilibrium it runs on (`OverlapHeteroExistence.sel_exists`) assume `hcov`:
in every state some project pays. Here that assumption is removed.

(i)   `no_kelly_joint`: the assumption is NECESSARY in the economy as it stands. If in some state every project pays
      zero, no household has a Kelly-optimal holding at any prices: its wealth in that state is zero whatever it
      holds, and log utility needs positive wealth in every state. So no period equilibrium (`SelEq`) exists.
      Joint failure is not a technicality the proofs avoid. Without a store of value it destroys equilibrium.
(ii)  `storage_exists`: add one storage asset that returns its unit in every state (the 689 reserve, or 600/601's
      storage), with productivity `θs > 0`, cost `cs ≥ 0` and capacity `Ks > 0`. The augmented economy has a period
      equilibrium with NO covering assumption on the projects: only that each project pays in some state (`hpay`).
      Joint failure in any number of states is allowed.
(iii) `holds_storage`: in that equilibrium every household holds a positive amount of storage whenever some
      state is a joint failure. Storage is held for exactly the reason (i) gives.

Into the loop: 683's `FStep` uses `sel_exists` through 680; running it on the augmented asset set gives the
loop with joint failure. That wiring (storage as an extra, non-voted, non-claimed asset in 507's layers) is
NOT re-done here.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace JointFailure
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) With a joint-failure state no holding is Kelly-optimal. -/
theorem no_kelly_joint {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} {s : Sx}
    (hfail : ∀ j, R s j = 0) : ¬ Kelly π R S q u := by
  intro hk
  have := hk.wpos s
  unfold W at this
  simp [hfail] at this

/-- (i) Hence no period equilibrium. -/
theorem no_eq_joint [Nonempty Hh] {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    {s : Sx} (hfail : ∀ j, R s j = 0) (q : J → ℝ) (u : Hh → J → ℝ) : ¬ SelEq θ K c π R S q u := by
  intro he
  exact no_kelly_joint hfail (he.kelly (Classical.arbitrary Hh))

/-- Payoffs with a storage asset `none` that returns one in every state. -/
def aug (R : Sx → J → ℝ) : Sx → Option J → ℝ := fun s o => o.elim 1 (R s)

def augP (x : ℝ) (p : J → ℝ) : Option J → ℝ := fun o => o.elim x p

/-- (ii) With storage, a period equilibrium exists with no covering assumption. -/
theorem storage_exists [Nonempty Hh] [Nonempty Sx] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hc0 : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j) {θs Ks cs : ℝ} (hθs : 0 < θs) (hcs : 0 ≤ cs)
    (hKs : 0 < Ks) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, SelEq (augP θs θ) (augP Ks K) (augP cs c) π (aug R) S q u := by
  refine sel_exists (fun o => ?_) (fun o => ?_) (fun o => ?_) hS hπ hπ1 (fun s o => ?_)
    (fun s => ⟨none, ?_⟩) (fun o => ?_)
  · cases o <;> simp [augP, hθs, hθ]
  · cases o <;> simp [augP, hcs, hc0]
  · cases o <;> simp [augP, hKs, hK]
  · cases o <;> simp [aug, hR]
  · simp [aug]
  · cases o with
    | none => exact ⟨Classical.arbitrary Sx, by simp [aug]⟩
    | some j => obtain ⟨s, hs⟩ := hpay j; exact ⟨s, by simpa [aug] using hs⟩

/-- (iii) If some state is a joint failure, every household holds storage. -/
theorem holds_storage {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : Option J → ℝ} {s : Sx}
    (hfail : ∀ j, R s j = 0) (hk : Kelly π (aug R) S q u) : 0 < u none := by
  have := hk.wpos s
  unfold W at this
  rw [Fintype.sum_option] at this
  simpa [aug, hfail] using this

end JointFailure

end

#print axioms JointFailure.no_eq_joint
#print axioms JointFailure.storage_exists
#print axioms JointFailure.holds_storage
