import ForwardFormation

/-! Stage 837: uniqueness of the forward-looking equilibrium without a contraction.

795 proves the forward-looking equilibrium unique when `V ↦ C(holdings(V))` is a contraction. Here two conditions
of a different kind each give uniqueness; neither needs a Lipschitz constant below one.

(i)   `fixed_unique_concave` and `forward_unique_concave` (several states): the map `Φ(V) = C(holdings(V))` is
      monotone (a higher continuation value in every state does not lower the cycle's payout in any state) and
      strictly sub-homogeneous on positive values (`λ Φ(V) < Φ(λ V)` in every state for `0 < λ < 1`: scaling every
      value down scales the payout down less than in proportion, as with concave payouts). Then there is at most one
      forward-looking equilibrium with positive continuation values. This is the Krasnoselskii argument: the largest
      `μ` with `μ V ≤ W` must be at least one.
(ii)  `forward_unique_anti` (one state): if `Φ` is antitone (a higher value lowers the payout, for example because
      buyers then hold more units and the per-unit payout is diluted), the equilibrium is unique.

In both cases price and holdings are then unique too (795 `forward_value_fixed`).

Not claimed: that the 788 cycle's `Φ` has either property in general; without one of these conditions or 795's
contraction, uniqueness is not proved. -/
noncomputable section
open scoped BigOperators
open Finset

namespace ForwardUnique
open ForwardFormation PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

variable {S : Type*} [Fintype S]

/-- (i) A monotone, strictly sub-homogeneous map has at most one positive fixed point. -/
theorem fixed_unique_concave [Nonempty S] {Φ : (S → ℝ) → (S → ℝ)}
    (hmono : ∀ V W : S → ℝ, V ≤ W → Φ V ≤ Φ W)
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ s, μ * Φ V s < Φ (μ • V) s)
    {V W : S → ℝ} (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s) (hVf : Φ V = V) (hWf : Φ W = W) : V = W := by
  have half : ∀ V W : S → ℝ, (∀ s, 0 < V s) → (∀ s, 0 < W s) → Φ V = V → Φ W = W → V ≤ W := by
    intro V W hV hW hVf hWf
    obtain ⟨s0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun s => W s / V s) Finset.univ_nonempty
    have hμpos : 0 < W s0 / V s0 := div_pos (hW s0) (hV s0)
    have hμV : (W s0 / V s0) • V ≤ W := fun s => by
      show W s0 / V s0 * V s ≤ W s
      have := hmin s (Finset.mem_univ s)
      rwa [le_div_iff₀ (hV s)] at this
    by_cases h1 : 1 ≤ W s0 / V s0
    · intro s
      have := hμV s
      simp only [Pi.smul_apply, smul_eq_mul] at this
      nlinarith [hV s]
    · push Not at h1
      exfalso
      have h2 := hmono _ _ hμV s0
      have h3 := hsub V hV _ hμpos h1 s0
      rw [hWf] at h2
      rw [hVf] at h3
      have : W s0 / V s0 * V s0 = W s0 := by field_simp [(hV s0).ne']
      linarith
  exact le_antisymm (half V W hV hW hVf hWf) (half W V hW hV hWf hVf)

/-- (ii) With one state an antitone map has at most one fixed point. -/
theorem fixed_unique_anti [Subsingleton S] {Φ : (S → ℝ) → (S → ℝ)}
    (hanti : ∀ V W : S → ℝ, V ≤ W → Φ W ≤ Φ V) {V W : S → ℝ} (hVf : Φ V = V) (hWf : Φ W = W) : V = W := by
  have tot : ∀ V W : S → ℝ, V ≤ W ∨ W ≤ V := by
    intro V W
    by_cases h : V ≤ W
    · exact Or.inl h
    · right
      obtain ⟨s, hs⟩ : ∃ s, ¬ V s ≤ W s := by simpa [Pi.le_def] using h
      intro s'
      rw [Subsingleton.elim s' s]
      exact (not_le.1 hs).le
  rcases tot V W with h | h
  · have := hanti V W h; rw [hVf, hWf] at this; exact le_antisymm h this
  · have := hanti W V h; rw [hVf, hWf] at this; exact le_antisymm this h

variable {I : Type*} [Fintype I]

/-- (i) The forward-looking equilibrium is unique under monotonicity and strict sub-homogeneity. -/
theorem forward_unique_concave [Nonempty S] {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    (hmono : ∀ V W : S → ℝ, V ≤ W → C (hold Pl E M V) ≤ C (hold Pl E M W))
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∀ s, μ * C (hold Pl E M V) s < C (hold Pl E M (μ • V)) s)
    {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ} (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C W q b)
    (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s) :
    V = W ∧ p = q ∧ a = b := by
  obtain ⟨hp, ha, hVf⟩ := forward_value_fixed h1
  obtain ⟨hq, hb, hWf⟩ := forward_value_fixed h2
  have hVW : V = W := fixed_unique_concave (Φ := fun V => C (hold Pl E M V)) hmono hsub hV hW hVf hWf
  subst hVW
  exact ⟨rfl, hp.trans hq.symm, ha.trans hb.symm⟩

/-- (ii) With one state the forward-looking equilibrium is unique when the map is antitone. -/
theorem forward_unique_anti [Subsingleton S] {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    (hanti : ∀ V W : S → ℝ, V ≤ W → C (hold Pl E M W) ≤ C (hold Pl E M V))
    {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ} (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C W q b) :
    V = W ∧ p = q ∧ a = b := by
  obtain ⟨hp, ha, hVf⟩ := forward_value_fixed h1
  obtain ⟨hq, hb, hWf⟩ := forward_value_fixed h2
  have hVW : V = W := fixed_unique_anti (Φ := fun V => C (hold Pl E M V)) hanti hVf hWf
  subst hVW
  exact ⟨rfl, hp.trans hq.symm, ha.trans hb.symm⟩

#print axioms ForwardUnique.fixed_unique_concave
#print axioms ForwardUnique.fixed_unique_anti
#print axioms ForwardUnique.forward_unique_concave
#print axioms ForwardUnique.forward_unique_anti

end ForwardUnique
