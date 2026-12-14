import SelectProfile

/-! Stage 721 (draft): a GREATEST foreseen profile (707's "symmetric, on paper" item).

Reflection `τ ↦ 1 − τ` swaps the two median conditions: "at least half the weight has favourite ≤ m" for the
reflected favourites `1 − t` at `1 − m` is "at least half the weight has favourite ≥ m" for `t` at `m`
(`refl_low`, `refl_high`). The reflected favourites `1 − fav(1 − τ)` are again monotone and in [0,1], so 707's
least foreseen profile of the reflected problem, reflected back, is a foreseen profile of the original problem
lying ABOVE every foreseen profile (`greatest_foreseen`).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset

namespace GreatestProfile
open ControlVotesForeseen ForeseenLoop SelectProfile

variable {ι : Type*} [Fintype ι]

lemma refl_low (w t : ι → ℝ) (m : ℝ) : Low w (fun k => 1 - t k) (1 - m) ↔ High w t m := by
  unfold Low High
  rw [Finset.filter_congr fun k _ => sub_le_sub_iff_left (1 : ℝ)]

lemma refl_high (w t : ι → ℝ) (m : ℝ) : High w (fun k => 1 - t k) (1 - m) ↔ Low w t m := by
  unfold Low High
  rw [Finset.filter_congr fun k _ => sub_le_sub_iff_left (1 : ℝ)]

variable {J Hh : Type*} [Fintype J] [Fintype Hh]

def rf (τ : J → ℝ) : J → ℝ := fun j => 1 - τ j

omit [Fintype J] in
lemma rf_rf (τ : J → ℝ) : rf (rf τ) = τ := funext fun j => by simp [rf]

omit [Fintype J] in
lemma rf_cube {τ : J → ℝ} (h : τ ∈ cube J) : rf τ ∈ cube J := fun j _ => by
  have := h j (Set.mem_univ _)
  exact ⟨by show 0 ≤ 1 - τ j; linarith [this.2], by show 1 - τ j ≤ 1; linarith [this.1]⟩

/-- Reflected favourites. -/
def favR (fav : J → Hh → (J → ℝ) → ℝ) : J → Hh → (J → ℝ) → ℝ := fun j k τ => 1 - fav j k (rf τ)

variable {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ}

omit [Fintype J] in
lemma fwd {τ : J → ℝ} (h : τ ∈ Fore (favR fav) (fun j k _ => wc j k)) :
    rf τ ∈ Fore fav (fun j k _ => wc j k) := by
  refine ⟨rf_cube h.1, fun j => ?_⟩
  obtain ⟨hl, hh⟩ := h.2 j
  have e : τ j = 1 - rf τ j := by simp [rf]
  simp only [favR] at hl hh
  rw [e] at hl hh
  exact ⟨(refl_high _ _ _).1 hh, (refl_low _ _ _).1 hl⟩

omit [Fintype J] in
lemma bwd {σ : J → ℝ} (h : σ ∈ Fore fav (fun j k _ => wc j k)) :
    rf σ ∈ Fore (favR fav) (fun j k _ => wc j k) := by
  refine ⟨rf_cube h.1, fun j => ?_⟩
  obtain ⟨hl, hh⟩ := h.2 j
  show Low (fun k => wc j k) (fun k => 1 - fav j k (rf (rf σ))) (1 - σ j) ∧
    High (fun k => wc j k) (fun k => 1 - fav j k (rf (rf σ))) (1 - σ j)
  rw [rf_rf]
  exact ⟨(refl_low _ _ _).2 hh, (refl_high _ _ _).2 hl⟩

/-- A greatest foreseen profile exists under monotone favourites and fixed weights. -/
theorem greatest_foreseen (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k τ, fav j k τ ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ j k (τ τ' : J → ℝ), τ ≤ τ' → fav j k τ ≤ fav j k τ') :
    ∃ τ ∈ Fore fav (fun j k _ => wc j k), ∀ τ' ∈ Fore fav (fun j k _ => wc j k), τ' ≤ τ := by
  have hI' : ∀ j k τ, favR fav j k τ ∈ Set.Icc (0 : ℝ) 1 := fun j k τ => by
    have := hI j k (rf τ)
    exact ⟨by show 0 ≤ 1 - fav j k (rf τ); linarith [this.2],
      by show 1 - fav j k (rf τ) ≤ 1; linarith [this.1]⟩
  have hmono' : ∀ j k (τ τ' : J → ℝ), τ ≤ τ' → favR fav j k τ ≤ favR fav j k τ' := by
    intro j k τ τ' h
    have hr : rf τ' ≤ rf τ := fun i => by show 1 - τ' i ≤ 1 - τ i; linarith [h i]
    show 1 - fav j k (rf τ) ≤ 1 - fav j k (rf τ')
    linarith [hmono j k _ _ hr]
  obtain ⟨τs, hτs, hmin⟩ := least_foreseen (fav := favR fav) hw hI' hmono'
  refine ⟨rf τs, fwd hτs, fun σ hσ j => ?_⟩
  have h1 : τs j ≤ rf σ j := hmin (rf σ) (bwd hσ) j
  show σ j ≤ 1 - τs j
  have h2 : rf σ j = 1 - σ j := rfl
  linarith

end GreatestProfile

end

#print axioms GreatestProfile.greatest_foreseen
