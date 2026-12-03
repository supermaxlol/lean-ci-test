import LeastFromBottom
import EffortLinear
import EffortSelect

/-! Stage 758 (draft): effort when the control vote reacts to contract values (714/750's open item; CLOSE_PLAN_2 T3).

750 showed the 507 owner valuation `val m j = m_j · E_p[r_j] / (4 κ_j)` is monotone in contract values `m` when the
control outcome is held fixed. Here the payoffs depend on the voted control profile `τ(m)`, the lowest weighted median
of household favourites (712/756): `τ(m) j = rmed (wc j) (fav j · m)`, and unit payoffs are `R s j (τ(m))`.
(i)   `voted_mono`: if favourites are monotone in `m`, the voted profile is monotone in `m` (756 `rmed_mono`).
(ii)  `vval_mono`: if in addition payoffs are nonnegative and nondecreasing in the voted profile, the valuation is
      monotone in `m ≥ 0`.
(iii) `vote_effort_select`: then on any box `[lo, hi]` (`lo ≥ 0`) mapped into itself there is a least and a greatest
      consistent contract value (714 `effort_select`, Tarski), so 703's loop runs with a canonical selection.
(iv)  `vote_not_mono` (NEGATIVE): without the alignment in (ii) monotonicity fails. One project, one household whose
      favourite equals the contract value, payoff `1 − τ` (the vote cuts owner payoff as promised value rises),
      `κ = 1/4`: the valuation is `m (1 − m)`, so `val(1/2) = 1/4 > 0 = val(1)`.
So the vote-reactive case is settled conditionally: monotone exactly when favourites and payoffs move together;
otherwise the route is learned `m` (681/703 `learn_geometric`), not Tarski.
Not claimed: existence of a consistent value without monotonicity on a box (Brouwer as in 704 needs continuity of the
vote, which the lowest median does not have in general); which fixed point learning reaches.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace VoteMonotone
open RetentionVote MedianStrategyProof LeastFromBottom EffortLinear

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype Hh]

/-- The voted control profile at contract values `m`. -/
def voted (fav : J → Hh → (J → ℝ) → ℝ) (wc : J → Hh → ℝ) (m : J → ℝ) : J → ℝ :=
  fun j => rmed (wc j) (fun k => fav j k m)

/-- Owner valuation with payoffs depending on the voted profile. -/
def vval (κ : J → ℝ) (p : Sx → ℝ) (R : Sx → J → (J → ℝ) → ℝ) (fav : J → Hh → (J → ℝ) → ℝ)
    (wc : J → Hh → ℝ) (m : J → ℝ) : J → ℝ :=
  val κ p (fun s j => R s j (voted fav wc m)) m

/-- (i) Monotone favourites give a monotone voted profile. -/
theorem voted_mono {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k m, fav j k m ∈ Icc (0 : ℝ) 1) (hmono : ∀ j k (m m' : J → ℝ), m ≤ m' → fav j k m ≤ fav j k m')
    {m m' : J → ℝ} (h : m ≤ m') : voted fav wc m ≤ voted fav wc m' := fun j =>
  rmed_mono (hw j) (fun k => hI j k m) (fun k => hI j k m') (fun k => hmono j k m m' h)

/-- (ii) Aligned favourites and payoffs give a monotone valuation. -/
theorem vval_mono {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) {p : Sx → ℝ} (hp : ∀ s, 0 ≤ p s)
    {R : Sx → J → (J → ℝ) → ℝ} (hR0 : ∀ s j τ, 0 ≤ R s j τ) (hRm : ∀ s j (τ τ' : J → ℝ), τ ≤ τ' → R s j τ ≤ R s j τ')
    {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k m, fav j k m ∈ Icc (0 : ℝ) 1) (hmono : ∀ j k (m m' : J → ℝ), m ≤ m' → fav j k m ≤ fav j k m')
    {m m' : J → ℝ} (hm0 : 0 ≤ m) (h : m ≤ m') : vval κ p R fav wc m ≤ vval κ p R fav wc m' := fun j => by
  unfold vval
  rw [val_eq, val_eq]
  have hτ := voted_mono hw hI hmono h
  have hE : ∑ s, p s * R s j (voted fav wc m) ≤ ∑ s, p s * R s j (voted fav wc m') :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hRm s j _ _ hτ) (hp s)
  have hE0 : 0 ≤ ∑ s, p s * R s j (voted fav wc m) := sum_nonneg fun s _ => mul_nonneg (hp s) (hR0 s j _)
  refine div_le_div_of_nonneg_right ?_ (by linarith [hκ j])
  exact mul_le_mul (h j) hE hE0 ((hm0 j).trans (h j))

/-- (iii) Least and greatest consistent contract values when the vote reacts. -/
theorem vote_effort_select [Fintype J] {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) {p : Sx → ℝ} (hp : ∀ s, 0 ≤ p s)
    {R : Sx → J → (J → ℝ) → ℝ} (hR0 : ∀ s j τ, 0 ≤ R s j τ) (hRm : ∀ s j (τ τ' : J → ℝ), τ ≤ τ' → R s j τ ≤ R s j τ')
    {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k m, fav j k m ∈ Icc (0 : ℝ) 1) (hmono : ∀ j k (m m' : J → ℝ), m ≤ m' → fav j k m ≤ fav j k m')
    {lo hi : J → ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hmap : ∀ m ∈ Icc lo hi, vval κ p R fav wc m ∈ Icc lo hi) :
    (∃ m ∈ Icc lo hi, vval κ p R fav wc m = m ∧ ∀ m' ∈ Icc lo hi, vval κ p R fav wc m' = m' → m ≤ m') ∧
      (∃ m ∈ Icc lo hi, vval κ p R fav wc m = m ∧ ∀ m' ∈ Icc lo hi, vval κ p R fav wc m' = m' → m' ≤ m) :=
  EffortSelect.effort_select hlh hmap fun _ hm _ _ h =>
    vval_mono hκ hp hR0 hRm hw hI hmono (hlo.trans hm.1) h

/-- One voter: the lowest median is the voter's favourite. -/
lemma rmed_one {t : Unit → ℝ} (ht : t () ∈ Icc (0 : ℝ) 1) : rmed (fun _ => (1 : ℝ)) t = t () := by
  have hw : ∀ k : Unit, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) k := fun _ => zero_le_one
  have ht' : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k => by cases k; exact ht
  refine le_antisymm (rmed_le hw ht' ht ?_) ?_
  · unfold ControlVotesForeseen.Low; simp
  · have hl := rmed_low hw ht'
    unfold ControlVotesForeseen.Low at hl
    by_contra hc
    have : ¬ t () ≤ rmed (fun _ => (1 : ℝ)) t := hc
    simp [this] at hl
    linarith

/-- (iv) NEGATIVE: a vote that cuts owner payoff as promised value rises breaks monotonicity. -/
theorem vote_not_mono :
    let fav : Unit → Unit → (Unit → ℝ) → ℝ := fun _ _ m => m ()
    let R : Unit → Unit → (Unit → ℝ) → ℝ := fun _ _ τ => 1 - τ ()
    vval (fun _ => 1 / 4) (fun _ => 1) R fav (fun _ _ => 1) (fun _ => 1) () <
      vval (fun _ => 1 / 4) (fun _ => 1) R fav (fun _ _ => 1) (fun _ => 1 / 2) () ∧
    (fun _ => (1 / 2 : ℝ)) ≤ (fun _ : Unit => (1 : ℝ)) := by
  intro fav R
  have h1 : rmed (fun _ => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) = 1 :=
    rmed_one (t := fun _ => 1) ⟨zero_le_one, le_rfl⟩
  have h2 : rmed (fun _ => (1 : ℝ)) (fun _ : Unit => (1 / 2 : ℝ)) = 1 / 2 :=
    rmed_one (t := fun _ => 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun _ => by norm_num⟩
  simp only [vval, val_eq, voted, fav, R, h1, h2, Finset.univ_unique, Finset.sum_singleton]
  norm_num

end VoteMonotone

end

#print axioms VoteMonotone.vval_mono
#print axioms VoteMonotone.vote_effort_select
#print axioms VoteMonotone.vote_not_mono
