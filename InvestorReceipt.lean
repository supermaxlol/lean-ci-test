import EndogenousShares

/-!
# Stage 847: what an investor receives inside the equilibrium (draft)

Stage 832 inserted an outside investor who must receive a required amount `Q`. Here the investor is a contributing
household of the Stage 846 equilibrium, and what it receives is derived.

(a) **Receipt (`investor_in_equilibrium`).** At the equilibrium of Stage 846 every contributor `i` of enterprise `j`
    gets back its contribution plus its dividend, `s + θ n = R s`, with `R ≥ 1`: no contributor receives less than
    it put in, and its receipt is exactly the equilibrium return times its own contribution.
(b) **A required amount `Q` (`meets_Q_iff`).** The dividend reaches `Q` exactly when `(R − 1) s ≥ Q`. This is a
    condition on the equilibrium, not a guarantee.
(c) **It can fail (`no_value_no_dividend`).** If the enterprise's equilibrium value is zero, the return is `1` and
    every dividend is zero, so no positive `Q` is met.
(d) **The least ownership share that pays `Q` (`least_share`).** With value `n > 0` it is `Q / n`; it is a feasible
    share (at most one) exactly when `Q ≤ n`, and any share paying at least `Q` is at least `Q / n`.

Not claimed: that a given `Q` is met (it depends on the equilibrium value); how `Q` itself would be set.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy EndogenousShares

namespace InvestorReceipt

/-- Contribution plus dividend is the return times the contribution. -/
theorem receipt {R s θ n : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) (hdiv : θ * n = (R - 1) * s) :
    s + θ * n = R * s ∧ s ≤ s + θ * n := by
  constructor
  · rw [hdiv]; ring
  · rw [hdiv]; nlinarith

theorem meets_Q_iff {R s θ n Q : ℝ} (hdiv : θ * n = (R - 1) * s) : Q ≤ θ * n ↔ Q ≤ (R - 1) * s := by
  rw [hdiv]

/-- Zero value: return one, zero dividend. -/
theorem no_value_no_dividend {R S s θ Q : ℝ} (hS : 0 < S) (hRS : (R - 1) * S = 0)
    (hdiv : θ * 0 = (R - 1) * s) (hQ : 0 < Q) : R = 1 ∧ θ * 0 < Q := by
  refine ⟨?_, by simpa using hQ⟩
  rcases mul_eq_zero.1 hRS with h | h
  · linarith
  · exact absurd h hS.ne'

theorem least_share {n Q : ℝ} (hn : 0 < n) :
    Q / n * n = Q ∧ (Q / n ≤ 1 ↔ Q ≤ n) ∧ ∀ β, Q ≤ β * n → Q / n ≤ β := by
  refine ⟨div_mul_cancel₀ Q hn.ne', by rw [div_le_one hn], fun β h => ?_⟩
  rwa [div_le_iff₀ hn]

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D]
  [Nonempty G] [DecidableEq D] [DecidableEq G]

/-- **The investor's receipt in the Stage 846 equilibrium.** -/
theorem investor_in_equilibrium (E : SeqEconomy I J D G) (s : J → I → ℝ → ℝ)
    (hsc : ∀ j i, Continuous (s j i)) (hs0 : ∀ j i R, 0 ≤ s j i R)
    (hmono : ∀ j, Monotone (Stot s j)) (hS1 : ∀ j, 0 < Stot s j 1)
    (hfund : ∀ i x, ∑ j, E.c j x < E.ω i x)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ p ∈ Pset D G, ∃ y : J → D × G → ℝ, ∃ R : J → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      ∀ j i, 1 ≤ R j ∧
        s j i (R j) + volShare s hsc hmono hS1 p y i j * val p (y j) = R j * s j i (R j) ∧
        s j i (R j) ≤ s j i (R j) + volShare s hsc hmono hS1 p y i j * val p (y j) ∧
        ∀ Q, Q ≤ volShare s hsc hmono hS1 p y i j * val p (y j) ↔ Q ≤ (R j - 1) * s j i (R j) := by
  obtain ⟨p, hp, x, y, R, hy, -, -, -, hR⟩ :=
    voluntary_equilibrium E s hsc hs0 hmono hS1 hfund hss
  refine ⟨p, hp, y, R, hy, fun j i => ?_⟩
  obtain ⟨-, h1, -, hi⟩ := hR j
  obtain ⟨-, hdiv, -⟩ := hi i
  obtain ⟨r1, r2⟩ := receipt h1 (hs0 j i (R j)) hdiv
  exact ⟨h1, r1, r2, fun Q => meets_Q_iff hdiv⟩

end InvestorReceipt
