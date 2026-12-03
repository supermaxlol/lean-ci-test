import Mathlib

/-! Stage 714 (draft): effort without the contraction condition (704's open item).

704 proved a consistent contract value `m = Φ(m)` exists (Brouwer) and is unique when the valuation `Φ` reacts to
`m` by less than one for one. Without that condition:

(i)   `two_consistent`: uniqueness genuinely fails. `Φ2 m = 1 + (m − 1)²` maps the box `[1, 2]` into itself, is
      continuous and nondecreasing there, and has TWO consistent values, `m ≡ 1` and `m ≡ 2` (self-fulfilling
      effort: owners who expect a high contract value induce the effort that makes it high).
(ii)  `least_fix`, `greatest_fix`: for any nondecreasing map of an interval `[a, b]` of a conditionally complete
      lattice into itself, a LEAST and a GREATEST fixed point exist (Tarski, by hand; no continuity).
(iii) `effort_select`: if the valuation is nondecreasing in contract values (higher promised value, more effort,
      higher unit payoff), a least and a greatest consistent contract value exist in the box. Either is a canonical
      selection, so 703's master loop runs with a within-period consistent value and no tie-breaking.

Not claimed: monotonicity of the 507 valuation in `m` (assumed; it says effort and payoffs rise with the promised
contract value); which consistent value adaptive learning (681) converges to.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: partly closed by later stages: valuation monotone in m: fixed-control case only (vote-reactive case OPEN) (750). The rest stays OPEN.
-/
noncomputable section
open Set

namespace EffortSelect

/-- (ii) Least fixed point of a nondecreasing self-map of an interval. -/
theorem least_fix {α : Type*} [ConditionallyCompleteLattice α] {a b : α} (hab : a ≤ b) {f : α → α}
    (hmap : ∀ x ∈ Icc a b, f x ∈ Icc a b)
    (hmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f x ≤ f y) :
    ∃ s ∈ Icc a b, f s = s ∧ ∀ x ∈ Icc a b, f x = x → s ≤ x := by
  let P : Set α := {x | x ∈ Icc a b ∧ f x ≤ x}
  have hbP : b ∈ P := ⟨⟨hab, le_rfl⟩, (hmap b ⟨hab, le_rfl⟩).2⟩
  have hne : P.Nonempty := ⟨b, hbP⟩
  have hbdd : BddBelow P := ⟨a, fun x hx => hx.1.1⟩
  have has : a ≤ sInf P := le_csInf hne fun x hx => hx.1.1
  have hsI : sInf P ∈ Icc a b := ⟨has, csInf_le hbdd hbP⟩
  have h1 : f (sInf P) ≤ sInf P :=
    le_csInf hne fun x hx => (hmono _ hsI x hx.1 (csInf_le hbdd hx)).trans hx.2
  have hfI := hmap _ hsI
  have h3 : sInf P ≤ f (sInf P) := csInf_le hbdd ⟨hfI, hmono _ hfI _ hsI h1⟩
  exact ⟨sInf P, hsI, le_antisymm h1 h3, fun x hx hfx => csInf_le hbdd ⟨hx, hfx.le⟩⟩

/-- (ii) Greatest fixed point of a nondecreasing self-map of an interval. -/
theorem greatest_fix {α : Type*} [ConditionallyCompleteLattice α] {a b : α} (hab : a ≤ b) {f : α → α}
    (hmap : ∀ x ∈ Icc a b, f x ∈ Icc a b)
    (hmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f x ≤ f y) :
    ∃ s ∈ Icc a b, f s = s ∧ ∀ x ∈ Icc a b, f x = x → x ≤ s := by
  let P : Set α := {x | x ∈ Icc a b ∧ x ≤ f x}
  have haP : a ∈ P := ⟨⟨le_rfl, hab⟩, (hmap a ⟨le_rfl, hab⟩).1⟩
  have hne : P.Nonempty := ⟨a, haP⟩
  have hbdd : BddAbove P := ⟨b, fun x hx => hx.1.2⟩
  have hsb : sSup P ≤ b := csSup_le hne fun x hx => hx.1.2
  have hsI : sSup P ∈ Icc a b := ⟨le_csSup hbdd haP, hsb⟩
  have h1 : sSup P ≤ f (sSup P) :=
    csSup_le hne fun x hx => hx.2.trans (hmono x hx.1 _ hsI (le_csSup hbdd hx))
  have hfI := hmap _ hsI
  have h3 : f (sSup P) ≤ sSup P := le_csSup hbdd ⟨hfI, hmono _ hsI _ hfI h1⟩
  exact ⟨sSup P, hsI, le_antisymm h3 h1, fun x hx hfx => le_csSup hbdd ⟨hx, hfx.ge⟩⟩

variable {J : Type*}

/-- The example valuation. -/
def Φ2 (m : J → ℝ) : J → ℝ := fun j => 1 + (m j - 1) ^ 2

/-- (i) Two consistent contract values. -/
theorem two_consistent [Nonempty J] :
    Φ2 (fun _ : J => (1 : ℝ)) = (fun _ => 1) ∧ Φ2 (fun _ : J => (2 : ℝ)) = (fun _ => 2) ∧
      (fun _ : J => (1 : ℝ)) ≠ (fun _ => 2) := by
  refine ⟨funext fun j => by simp [Φ2], funext fun j => by norm_num [Φ2], fun h => ?_⟩
  have := congrFun h (Classical.arbitrary J)
  norm_num at this

/-- (i) The example satisfies every hypothesis of 704's existence theorem and is nondecreasing. -/
theorem two_consistent_hyp :
    Continuous (Φ2 (J := J)) ∧
      (∀ m ∈ Icc (fun _ : J => (1 : ℝ)) (fun _ => 2), Φ2 m ∈ Icc (fun _ : J => (1 : ℝ)) (fun _ => 2)) ∧
      (∀ m ∈ Icc (fun _ : J => (1 : ℝ)) (fun _ => 2), ∀ m' ∈ Icc (fun _ : J => (1 : ℝ)) (fun _ => 2),
        m ≤ m' → Φ2 m ≤ Φ2 m') := by
  refine ⟨continuous_pi fun j => by unfold Φ2; fun_prop, fun m hm => ⟨fun j => ?_, fun j => ?_⟩,
    fun m hm m' hm' hle j => ?_⟩
  · have := sq_nonneg (m j - 1); simp only [Φ2]; linarith
  · have a := hm.1 j; have b := hm.2 j; simp only at a b; simp only [Φ2]; nlinarith
  · have a := hm.1 j; have b := hle j; simp only at a; simp only [Φ2]; nlinarith

/-- (iii) Least and greatest consistent contract values under a nondecreasing valuation. -/
theorem effort_select [Fintype J] {lo hi : J → ℝ} (hlh : lo ≤ hi) {Φ : (J → ℝ) → (J → ℝ)}
    (hmap : ∀ m ∈ Icc lo hi, Φ m ∈ Icc lo hi)
    (hmono : ∀ m ∈ Icc lo hi, ∀ m' ∈ Icc lo hi, m ≤ m' → Φ m ≤ Φ m') :
    (∃ m ∈ Icc lo hi, Φ m = m ∧ ∀ m' ∈ Icc lo hi, Φ m' = m' → m ≤ m') ∧
      (∃ m ∈ Icc lo hi, Φ m = m ∧ ∀ m' ∈ Icc lo hi, Φ m' = m' → m' ≤ m) :=
  ⟨least_fix hlh hmap hmono, greatest_fix hlh hmap hmono⟩

end EffortSelect

end

#print axioms EffortSelect.least_fix
#print axioms EffortSelect.two_consistent
#print axioms EffortSelect.effort_select
