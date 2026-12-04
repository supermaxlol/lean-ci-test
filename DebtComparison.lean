import Mathlib

/-!
# Stage 851: ownership against debt, at equal expected compensation (draft)

An operator runs a project with revenue `X ω ≥ 0` in state `ω` (probabilities `π`). The outside investor is paid in
one of two ways:

* **ownership**: a share `β ∈ (0, 1)` of revenue, `β X`;
* **debt**: a fixed claim `F ≥ 0`, of which the investor receives `min(F, X)` (limited liability).

The comparison holds the investor's expected compensation equal: `E[min(F, X)] = β E[X]`.

(a) **Shortfall (`ownership_never_short`, `debt_short`).** The ownership claim is paid in full in every state: there
    is no promise that revenue can fail to meet. The debt claim falls short by `F − X > 0` in exactly the states with
    `X < F`.
(b) **Who bears the risk (`operator_prefers_ownership`).** At equal expected compensation, every risk-averse operator
    (concave utility, given by a supergradient) weakly prefers ownership: the operator's residual under debt,
    `max(X − F, 0)`, is a spread of the residual `(1 − β) X` under ownership.
(c) **The other side (`investor_prefers_debt`).** By the same argument every risk-averse investor weakly prefers
    debt: `β X` is a spread of `min(F, X)`.

So ownership does not remove risk: it moves it from the operator to the investor. Ownership removes default
(a promise larger than what was produced), and it is preferred by the operator; the investor must be paid for
bearing revenue risk, which this stage does not price.

Not claimed: that ownership is better for everyone, or a ranking with different expected compensation.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace DebtComparison

variable {Ω : Type*} [Fintype Ω]

/-- **Spread lemma.** If `B − A` is non-positive below a threshold of `X` and non-negative above it, `A` is
at most `a₀` below and at least `a₀` above, and the two have the same mean, then every concave `u`
(with supergradient `m`) has `E u(B) ≤ E u(A)`. -/
theorem spread (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (u m : ℝ → ℝ) (hm : Antitone m)
    (hsg : ∀ a b, u b ≤ u a + m a * (b - a)) (A B X : Ω → ℝ) (t a₀ : ℝ)
    (hAlo : ∀ ω, X ω ≤ t → A ω ≤ a₀) (hAhi : ∀ ω, t ≤ X ω → a₀ ≤ A ω)
    (hlo : ∀ ω, X ω ≤ t → B ω ≤ A ω) (hhi : ∀ ω, t ≤ X ω → A ω ≤ B ω)
    (hmean : ∑ ω, π ω * B ω = ∑ ω, π ω * A ω) :
    ∑ ω, π ω * u (B ω) ≤ ∑ ω, π ω * u (A ω) := by
  have hpt : ∀ ω, u (B ω) ≤ u (A ω) + m a₀ * (B ω - A ω) := by
    intro ω
    have h := hsg (A ω) (B ω)
    rcases le_total (X ω) t with hx | hx
    · have h1 : m a₀ ≤ m (A ω) := hm (hAlo ω hx)
      have h2 : B ω - A ω ≤ 0 := by linarith [hlo ω hx]
      nlinarith
    · have h1 : m (A ω) ≤ m a₀ := hm (hAhi ω hx)
      have h2 : 0 ≤ B ω - A ω := by linarith [hhi ω hx]
      nlinarith
  have hs : ∑ ω, π ω * u (B ω) ≤ ∑ ω, π ω * (u (A ω) + m a₀ * (B ω - A ω)) :=
    Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hπ ω))
  have he : ∑ ω, π ω * (u (A ω) + m a₀ * (B ω - A ω))
      = ∑ ω, π ω * u (A ω) + m a₀ * (∑ ω, π ω * B ω - ∑ ω, π ω * A ω) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => by ring)
  rw [he, hmean, sub_self, mul_zero, add_zero] at hs
  exact hs

/-- **Ownership never falls short.** The owner is promised `β X` and receives `β X`. -/
theorem ownership_never_short (β : ℝ) (X : Ω → ℝ) (ω : Ω) : β * X ω - β * X ω = 0 := sub_self _

/-- **Debt falls short exactly when revenue is below the claim.** -/
theorem debt_short (F : ℝ) (X : Ω → ℝ) (ω : Ω) : 0 < F - min F (X ω) ↔ X ω < F := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    rw [min_eq_left hc] at h
    linarith
  · intro h
    rw [min_eq_right h.le]
    linarith

variable (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (β F : ℝ)
  (hβ0 : 0 < β) (hβ1 : β < 1) (hF : 0 ≤ F)
  (heq : ∑ ω, π ω * min F (X ω) = ∑ ω, π ω * (β * X ω))

include hX hβ0 hβ1 hF in
/-- The two residuals and the two investor payments cross once, at revenue `F / β`. -/
theorem crossing (ω : Ω) :
    (X ω ≤ F / β → X ω - min F (X ω) ≤ (1 - β) * X ω) ∧
    (F / β ≤ X ω → (1 - β) * X ω ≤ X ω - min F (X ω)) := by
  have hFt : F ≤ F / β := by rw [le_div_iff₀ hβ0]; nlinarith
  constructor
  · intro h
    have h' : β * X ω ≤ F := by rw [le_div_iff₀ hβ0] at h; linarith
    rcases le_total F (X ω) with hc | hc
    · rw [min_eq_left hc]; linarith
    · rw [min_eq_right hc]; nlinarith [hX ω]
  · intro h
    have h' : F ≤ β * X ω := by rw [div_le_iff₀ hβ0] at h; linarith
    rw [min_eq_left (hFt.trans h)]
    linarith

include hπ hX hβ0 hβ1 hF heq in
/-- **The operator prefers ownership.** At equal expected compensation, every concave utility
of the operator's residual is at least as high under ownership as under debt. -/
theorem operator_prefers_ownership (u m : ℝ → ℝ) (hm : Antitone m)
    (hsg : ∀ a b, u b ≤ u a + m a * (b - a)) :
    ∑ ω, π ω * u (X ω - min F (X ω)) ≤ ∑ ω, π ω * u ((1 - β) * X ω) := by
  refine spread π hπ u m hm hsg (fun ω => (1 - β) * X ω) (fun ω => X ω - min F (X ω)) X (F / β)
    ((1 - β) * (F / β)) (fun ω h => mul_le_mul_of_nonneg_left h (by linarith))
    (fun ω h => mul_le_mul_of_nonneg_left h (by linarith))
    (fun ω h => (crossing X hX β F hβ0 hβ1 hF ω).1 h)
    (fun ω h => (crossing X hX β F hβ0 hβ1 hF ω).2 h) ?_
  have e1 : ∑ ω, π ω * (X ω - min F (X ω)) = ∑ ω, π ω * X ω - ∑ ω, π ω * min F (X ω) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun ω _ => by ring)
  have e2 : ∑ ω, π ω * ((1 - β) * X ω) = ∑ ω, π ω * X ω - ∑ ω, π ω * (β * X ω) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun ω _ => by ring)
  rw [e1, e2, heq]

include hπ hX hβ0 hβ1 hF heq in
/-- **The investor prefers debt.** At equal expected compensation, every concave utility of the
investor's payment is at least as high under debt as under ownership. -/
theorem investor_prefers_debt (u m : ℝ → ℝ) (hm : Antitone m)
    (hsg : ∀ a b, u b ≤ u a + m a * (b - a)) :
    ∑ ω, π ω * u (β * X ω) ≤ ∑ ω, π ω * u (min F (X ω)) := by
  have hFt : F ≤ F / β := by rw [le_div_iff₀ hβ0]; nlinarith
  refine spread π hπ u m hm hsg (fun ω => min F (X ω)) (fun ω => β * X ω) X (F / β) F
    (fun ω _ => min_le_left _ _) (fun ω h => le_min le_rfl (hFt.trans h)) (fun ω h => ?_)
    (fun ω h => ?_) heq.symm
  · have := (crossing X hX β F hβ0 hβ1 hF ω).1 h
    simp only
    linarith
  · have := (crossing X hX β F hβ0 hβ1 hF ω).2 h
    simp only
    linarith

end DebtComparison
