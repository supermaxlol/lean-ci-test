import IntegratedOwnershipEconomy

/-!
# Stage 847: dynamics, ownership vs. debt, and efficiency in the integrated economy

Stage 846 (`IntegratedOwnershipEconomy`) proves one simultaneous equilibrium coupling household
contributions, enterprise production, fund ownership acquisition, physical claims reserves,
evidence-determined payouts, and date-by-date market clearing under a single endogenous price
system `(p, v)`.

This module resolves three structural open questions directly on top of that integrated economy:

1. **Ownership against fixed-claim debt at endogenous equilibrium revenues (`integrated_equilibrium_debt_comparison`).**
   For any enterprise `j` in an `IntegratedOwnershipEconomy` equilibrium, operating-date revenues
   `X d = vd p d (y j)` are proved non-negative at every `d ≠ d₀`. Comparing an ownership share
   `β ∈ (0, 1)` against a fixed-claim debt `F₀ ≥ 0` at equal expected investor compensation
   `E[min(F₀, X)] = E[β X]`:
   * ownership never falls short in any state (`integrated_ownership_never_short`);
   * debt falls short strictly in exactly the states `X d < F₀` (`integrated_debt_short`), and
     strictly defaults in at least one state whenever the worst-state revenue lies below `β` times
     mean revenue (`strict_debt_default_of_dispersion`);
   * every risk-averse operator (concave utility) weakly prefers ownership
     (`integrated_operator_prefers_ownership`), while every risk-averse investor weakly prefers
     debt (`integrated_investor_prefers_debt`). Ownership removes default and transfers revenue
     risk from the operator to the investor.

2. **Infinite-horizon integrated path with physical storage and endogenous ownership inheritance
   (`integrated_dynamic_path`).**
   Closes the Stage 843 gap (no carry-over across periods) directly for `IntegratedOwnershipEconomy`:
   an infinite sequence `t = 0, 1, 2, ...` of integrated equilibria in which BOTH
   * physical goods carry forward from period `t`'s chosen holdings into period `t + 1`'s endowments
     via any non-negative storage map `Λ` (instantiated by `storeCarry`), AND
   * founding enterprise ownership `θ (t + 1)` evolves dynamically from period `t`'s
     fund-intermediated ownership acquisition `A f j` and household contribution shares
     `h i f / H f` (with turnover weight `μ ∈ [0, 1)`), preserving interior positivity, unit sum,
     and full integrated equilibrium at every period.

3. **Sharp efficiency boundary of the integrated economy.**
   * **Positive (`integrated_first_welfare`):** whenever an integrated equilibrium's households are
     also optimal on single intertemporal value budgets `val p x' ≤ val p (x i)` (aligned
     intertemporal shadow prices), the equilibrium allocation is Pareto efficient among all
     physically feasible production and consumption reallocations (holding reserve protection
     fixed).
   * **Negative (`integrated_date_budgets_inefficient`):** without intertemporal credit, date-by-date
     budgets can fail Pareto efficiency even when physical reserve storage is available inside the
     fund: we construct a concrete 2-household, 2-date `OwnershipEconomy` (`ineffEconomy`) where
     every integrated equilibrium gives household `false` utility `≤ 42` and household `true`
     utility `≤ 16`, while a physically feasible reallocation using the same endowments and storage
     gives `(45, 27)`, strictly improving both households.

Not claimed: perfect foresight of future period prices across periods `t` in `integrated_dynamic_path`;
uniqueness or stability of the integrated equilibrium; or that ownership dominates debt for both
operator and investor simultaneously.
-/

noncomputable section
open scoped BigOperators
open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy

namespace DynamicIntegratedEconomy

/-! ### Part 1: Ownership vs. fixed-claim debt at endogenous equilibrium revenues -/

section DebtComparison

variable {D : Type*}

/-- **Spread lemma over a finite set of states `s`.** If `B − A` crosses `0` once from below to
above as `X` crosses `t`, `A` crosses `a₀` in the same direction, and `B` and `A` have the same
`π`-weighted mean on `s`, then every concave utility `u` (with antitone supergradient `m`) gives
at least as high expected utility to `A` as to `B`. -/
theorem spread_finset (s : Finset D) (π : D → ℝ) (hπ : ∀ d ∈ s, 0 ≤ π d)
    (u m : ℝ → ℝ) (hm : Antitone m) (hsg : ∀ a b, u b ≤ u a + m a * (b - a))
    (A B X : D → ℝ) (t a₀ : ℝ)
    (hAlo : ∀ d ∈ s, X d ≤ t → A d ≤ a₀) (hAhi : ∀ d ∈ s, t ≤ X d → a₀ ≤ A d)
    (hlo : ∀ d ∈ s, X d ≤ t → B d ≤ A d) (hhi : ∀ d ∈ s, t ≤ X d → A d ≤ B d)
    (hmean : ∑ d ∈ s, π d * B d = ∑ d ∈ s, π d * A d) :
    ∑ d ∈ s, π d * u (B d) ≤ ∑ d ∈ s, π d * u (A d) := by
  have hpt : ∀ d ∈ s, u (B d) ≤ u (A d) + m a₀ * (B d - A d) := by
    intro d hd
    have h := hsg (A d) (B d)
    rcases le_total (X d) t with hx | hx
    · have h1 : m a₀ ≤ m (A d) := hm (hAlo d hd hx)
      have h2 : B d - A d ≤ 0 := by linarith [hlo d hd hx]
      nlinarith
    · have h1 : m (A d) ≤ m a₀ := hm (hAhi d hd hx)
      have h2 : 0 ≤ B d - A d := by linarith [hhi d hd hx]
      nlinarith
  have hs : ∑ d ∈ s, π d * u (B d) ≤ ∑ d ∈ s, π d * (u (A d) + m a₀ * (B d - A d)) :=
    Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hpt d hd) (hπ d hd))
  have he : ∑ d ∈ s, π d * (u (A d) + m a₀ * (B d - A d))
      = (∑ d ∈ s, π d * u (A d)) + m a₀ * ((∑ d ∈ s, π d * B d) - ∑ d ∈ s, π d * A d) := by
    have h1 : ∀ d ∈ s, π d * (u (A d) + m a₀ * (B d - A d))
        = π d * u (A d) + m a₀ * (π d * B d - π d * A d) := fun d _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [he, hmean, sub_self, mul_zero, add_zero] at hs
  exact hs

/-- Ownership claim never falls short of its promise. -/
theorem integrated_ownership_never_short (β : ℝ) (X : D → ℝ) (d : D) :
    β * X d - β * X d = 0 := sub_self _

/-- Fixed-claim debt falls short strictly if and only if revenue is below face value. -/
theorem integrated_debt_short (F₀ : ℝ) (X : D → ℝ) (d : D) :
    0 < F₀ - min F₀ (X d) ↔ X d < F₀ := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [min_eq_left hc] at h
    linarith
  · intro h
    rw [min_eq_right h.le]
    linarith

/-- Single-crossing of debt and ownership residuals at revenue `F₀ / β`. -/
theorem integrated_crossing {X : D → ℝ} (hX : ∀ d, 0 ≤ X d) {β F₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hF : 0 ≤ F₀) (d : D) :
    (X d ≤ F₀ / β → X d - min F₀ (X d) ≤ (1 - β) * X d) ∧
    (F₀ / β ≤ X d → (1 - β) * X d ≤ X d - min F₀ (X d)) := by
  have hFt : F₀ ≤ F₀ / β := by rw [le_div_iff₀ hβ0]; nlinarith
  constructor
  · intro h
    have h' : β * X d ≤ F₀ := by rw [le_div_iff₀ hβ0] at h; linarith
    rcases le_total F₀ (X d) with hc | hc
    · rw [min_eq_left hc]; linarith
    · rw [min_eq_right hc]; nlinarith [hX d]
  · intro h
    have h' : F₀ ≤ β * X d := by rw [div_le_iff₀ hβ0] at h; linarith
    rw [min_eq_left (hFt.trans h)]
    linarith

/-- **Strict debt default under revenue dispersion:** if some state `d₀ ∈ s` has revenue
strictly below `β` times mean revenue, then any equal-expected-compensation debt contract
strictly defaults in state `d₀`. -/
theorem strict_debt_default_of_dispersion (s : Finset D) (π : D → ℝ) (hπ : ∀ d ∈ s, 0 ≤ π d)
    (hπsum : 0 < ∑ d ∈ s, π d) (X : D → ℝ) {β F₀ : ℝ}
    (heq : ∑ d ∈ s, π d * min F₀ (X d) = ∑ d ∈ s, π d * (β * X d))
    {d_lo : D} (hlow : X d_lo * (∑ d ∈ s, π d) < ∑ d ∈ s, π d * (β * X d)) :
    0 < F₀ - min F₀ (X d_lo) := by
  rw [integrated_debt_short]
  by_contra hle
  push Not at hle
  have h1 : ∑ d ∈ s, π d * min F₀ (X d) ≤ ∑ d ∈ s, π d * F₀ :=
    Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (min_le_left _ _) (hπ d hd))
  have h2 : ∑ d ∈ s, π d * F₀ = F₀ * ∑ d ∈ s, π d := by rw [← Finset.sum_mul]; ring
  have h3 : F₀ * ∑ d ∈ s, π d ≤ X d_lo * ∑ d ∈ s, π d :=
    mul_le_mul_of_nonneg_right hle hπsum.le
  linarith

/-- **Operator prefers ownership at equilibrium revenues:** for any non-negative revenue profile
`X` on `s`, at equal expected investor compensation every risk-averse operator weakly prefers
ownership to fixed-claim debt. -/
theorem integrated_operator_prefers_ownership (s : Finset D) (π : D → ℝ) (hπ : ∀ d ∈ s, 0 ≤ π d)
    (X : D → ℝ) (hX : ∀ d ∈ s, 0 ≤ X d) {β F₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hF : 0 ≤ F₀)
    (heq : ∑ d ∈ s, π d * min F₀ (X d) = ∑ d ∈ s, π d * (β * X d))
    (u m : ℝ → ℝ) (hm : Antitone m) (hsg : ∀ a b, u b ≤ u a + m a * (b - a)) :
    ∑ d ∈ s, π d * u (X d - min F₀ (X d)) ≤ ∑ d ∈ s, π d * u ((1 - β) * X d) := by
  have hX' : ∀ d ∈ s, (X d ≤ F₀ / β → X d - min F₀ (X d) ≤ (1 - β) * X d) ∧
      (F₀ / β ≤ X d → (1 - β) * X d ≤ X d - min F₀ (X d)) := fun d hd => by
    have hFt : F₀ ≤ F₀ / β := by rw [le_div_iff₀ hβ0]; nlinarith
    constructor
    · intro h
      have h' : β * X d ≤ F₀ := by rw [le_div_iff₀ hβ0] at h; linarith
      rcases le_total F₀ (X d) with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; nlinarith [hX d hd]
    · intro h
      have h' : F₀ ≤ β * X d := by rw [div_le_iff₀ hβ0] at h; linarith
      rw [min_eq_left (hFt.trans h)]; linarith
  refine spread_finset s π hπ u m hm hsg (fun d => (1 - β) * X d) (fun d => X d - min F₀ (X d))
    X (F₀ / β) ((1 - β) * (F₀ / β))
    (fun d _ h => mul_le_mul_of_nonneg_left h (by linarith))
    (fun d _ h => mul_le_mul_of_nonneg_left h (by linarith))
    (fun d hd h => (hX' d hd).1 h) (fun d hd h => (hX' d hd).2 h) ?_
  have e1 : ∑ d ∈ s, π d * (X d - min F₀ (X d))
      = (∑ d ∈ s, π d * X d) - ∑ d ∈ s, π d * min F₀ (X d) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun d _ => by ring)
  have e2 : ∑ d ∈ s, π d * ((1 - β) * X d)
      = (∑ d ∈ s, π d * X d) - ∑ d ∈ s, π d * (β * X d) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [e1, e2, heq]

/-- **Investor prefers debt at equilibrium revenues:** symmetrically, at equal expected
compensation every risk-averse investor weakly prefers the fixed claim `min(F₀, X)` to `β X`. -/
theorem integrated_investor_prefers_debt (s : Finset D) (π : D → ℝ) (hπ : ∀ d ∈ s, 0 ≤ π d)
    (X : D → ℝ) (hX : ∀ d ∈ s, 0 ≤ X d) {β F₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hF : 0 ≤ F₀)
    (heq : ∑ d ∈ s, π d * min F₀ (X d) = ∑ d ∈ s, π d * (β * X d))
    (u m : ℝ → ℝ) (hm : Antitone m) (hsg : ∀ a b, u b ≤ u a + m a * (b - a)) :
    ∑ d ∈ s, π d * u (β * X d) ≤ ∑ d ∈ s, π d * u (min F₀ (X d)) := by
  have hFt : F₀ ≤ F₀ / β := by rw [le_div_iff₀ hβ0]; nlinarith
  refine spread_finset s π hπ u m hm hsg (fun d => min F₀ (X d)) (fun d => β * X d)
    X (F₀ / β) F₀
    (fun _ _ _ => min_le_left _ _)
    (fun _ _ h => le_min le_rfl (hFt.trans h))
    (fun d hd h => by
      have h' : β * X d ≤ F₀ := by rw [le_div_iff₀ hβ0] at h; linarith
      rcases le_total F₀ (X d) with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; nlinarith [hX d hd])
    (fun d _ h => by
      have h' : F₀ ≤ β * X d := by rw [div_le_iff₀ hβ0] at h; linarith
      rw [min_eq_left (hFt.trans h)]; linarith)
    heq.symm

/-- **Ownership vs. debt inside the integrated ownership-based financial equilibrium:**
in an equilibrium of `OwnershipEconomy`, for any enterprise `j` with endogenous equilibrium
operating revenues `X d = vd p d (y j) ≥ 0` across `E.laterDates`, comparing ownership `β`
against any equal-expected-compensation debt contract `F₀` yields zero ownership default,
exact debt shortfall, strict default under revenue dispersion, operator preference for ownership,
and investor preference for debt — all at the derived equilibrium prices and production. -/
theorem integrated_equilibrium_debt_comparison
    {I J F G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
    [Nonempty J] [Nonempty F] [Nonempty G]
    [DecidableEq D] [DecidableEq G] [DecidableEq J]
    (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (j : J) (π : D → ℝ) (hπ : ∀ d ∈ E.laterDates, 0 ≤ π d) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ _x : I → D × G → ℝ, ∃ h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let X : D → ℝ := fun d => vd p d (y j)
      -- Full equilibrium operating non-negativity and market clearing
      (∀ d ∈ E.laterDates, 0 ≤ X d) ∧
      (∀ j', y j' ∈ E.Y j' ∧ ∀ y' ∈ E.Y j', val p y' ≤ val p (y j')) ∧
      (∀ f d, d ≠ E.d₀ →
        ClaimsIncentive.gain (1 - E.αe f (u f).2.2)
          (val (blockD pv d) (E.Lfal f d)) (val (blockD pv d) (E.Kstk f d)) ≤ 0) ∧
      (∀ j', ∑ f, (∑ i, h i f) * (u f).1 j' ≤ 1) ∧
      -- Debt vs. ownership comparison at the endogenous equilibrium revenues X
      ∀ (β F₀ : ℝ), 0 < β → β < 1 → 0 ≤ F₀ →
        (∑ d ∈ E.laterDates, π d * min F₀ (X d) = ∑ d ∈ E.laterDates, π d * (β * X d)) →
        (∀ d ∈ E.laterDates, β * X d - β * X d = 0 ∧ (0 < F₀ - min F₀ (X d) ↔ X d < F₀)) ∧
        (∀ (uo mo : ℝ → ℝ), Antitone mo → (∀ a b, uo b ≤ uo a + mo a * (b - a)) →
          ∑ d ∈ E.laterDates, π d * uo (X d - min F₀ (X d))
            ≤ ∑ d ∈ E.laterDates, π d * uo ((1 - β) * X d)) ∧
        (∀ (ui mi : ℝ → ℝ), Antitone mi → (∀ a b, ui b ≤ ui a + mi a * (b - a)) →
          ∑ d ∈ E.laterDates, π d * ui (β * X d)
            ≤ ∑ d ∈ E.laterDates, π d * ui (min F₀ (X d))) := by
  obtain ⟨pv, hpv, x, h, y, u, h1, _, _, h4, _, _, hc0J, _⟩ :=
    E.integrated_ownership_equilibrium hss
  have hX : ∀ d ∈ E.laterDates, 0 ≤ vd (pg pv) d (y j) := fun d hd =>
    (h1 j).2.2.2.1 d (E.mem_laterDates.1 hd)
  refine ⟨pv, hpv, x, h, y, u, hX, fun j' => ⟨(h1 j').1, (h1 j').2.1⟩,
    fun f d hd => ((h4 f).1 d hd).1, hc0J, fun β F₀ hβ0 hβ1 hF heq =>
      ⟨fun d _ => ⟨integrated_ownership_never_short β (fun d => vd (pg pv) d (y j)) d,
          integrated_debt_short F₀ (fun d => vd (pg pv) d (y j)) d⟩,
       fun uo mo hm hsg =>
         integrated_operator_prefers_ownership E.laterDates π hπ (fun d => vd (pg pv) d (y j))
           hX hβ0 hβ1 hF heq uo mo hm hsg,
       fun ui mi hm hsg =>
         integrated_investor_prefers_debt E.laterDates π hπ (fun d => vd (pg pv) d (y j))
           hX hβ0 hβ1 hF heq ui mi hm hsg⟩⟩

end DebtComparison

/-! ### Part 2: Infinite-horizon integrated path with physical storage and ownership inheritance -/

section InfiniteDynamic

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

/-- A full equilibrium tuple `(pv, x, h, y, u)` of `OwnershipEconomy`. -/
abbrev EqTuple (I J F D G : Type*) :=
  (((D × G) ⊕ J) → ℝ) × (I → D × G → ℝ) × (I → F → ℝ) ×
    (J → D × G → ℝ) × (F → FundPlan J D G)

/-- Full integrated equilibrium predicate for a period economy `E`. -/
def IsIntegratedEq (E : OwnershipEconomy I J F D G) (z : EqTuple I J F D G) : Prop :=
  let pv := z.1
  let x := z.2.1
  let h := z.2.2.1
  let y := z.2.2.2.1
  let u := z.2.2.2.2
  let p := pg pv
  let v := ve pv
  let H : F → ℝ := fun f => ∑ i, h i f
  let A : F → J → ℝ := fun f j => H f * (u f).1 j
  let R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
  let q : F → ℝ := fun f =>
    (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
  let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
  let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
  let divF : F → D → ℝ := fun f d =>
    (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
  pv ∈ PFin D G J E.d₀ ∧
  (∀ j, y j ∈ E.Y j ∧ (∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
    0 ≤ val p (y j) ∧ (∀ d, d ≠ E.d₀ → 0 ≤ vd p d (y j))) ∧
  (∀ f, u f ∈ E.fundFeas f pv ∧
    (∀ u' ∈ E.fundFeas f pv, E.fundObj f pv y u' ≤ E.fundObj f pv y (u f)) ∧
    (∑ i, q f * h i f) = (∑ j, v j * A f j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d)) ∧
  (∀ f d, d ≠ E.d₀ →
    H f * (honP f d + falL f d) ≤ val (blockD pv d) (R f d) ∧ 0 ≤ divF f d ∧
    ClaimsIncentive.gain (1 - E.αe f (u f).2.2)
      (val (blockD pv d) (E.Lfal f d)) (val (blockD pv d) (E.Kstk f d)) ≤ 0) ∧
  (∀ i, (∀ s, 0 ≤ x i s) ∧ (∀ f, 0 ≤ h i f) ∧
    (vd p E.d₀ (x i) + ∑ f, q f * h i f
      ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
    (∀ d, d ≠ E.d₀ → vd p d (x i)
      ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
    (∀ (x' : D × G → ℝ) (h' : F → ℝ), (∀ s, 0 ≤ x' s) → (∀ f, 0 ≤ h' f) →
      (vd p E.d₀ x' + ∑ f, q f * h' f
        ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) →
      (∀ d, d ≠ E.d₀ → vd p d x'
        ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) →
      E.U i x' ≤ E.U i (x i))) ∧
  (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, R f d g)
    ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
  (∀ j, ∑ f, A f j ≤ 1) ∧
  (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
    ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, R f d g)

/-- Semi-strict quasi-concavity of household utilities. -/
def SQC (E : OwnershipEconomy I J F D G) : Prop :=
  ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
    E.U i x < E.U i ((1 - t) • x + t • x')

omit [Nonempty I] in
theorem exists_integrated_eq (E : OwnershipEconomy I J F D G) (hss : SQC E) :
    ∃ z : EqTuple I J F D G, IsIntegratedEq E z := by
  obtain ⟨pv, hpv, x, h, y, u, h1, h2, h3, h4, h5, hc0G, hc0J, hcD⟩ :=
    E.integrated_ownership_equilibrium hss
  exact ⟨(pv, x, h, y, u), hpv,
    fun j => ⟨(h1 j).1, (h1 j).2.1, (h1 j).2.2.1, (h1 j).2.2.2.1⟩,
    h2,
    fun f d hd => ⟨(h3 f d hd).1, (h3 f d hd).2, ((h4 f).1 d hd).1⟩,
    fun i => ⟨(h5 i).1, (h5 i).2.1, (h5 i).2.2.1, (h5 i).2.2.2.1, (h5 i).2.2.2.2.1⟩,
    hc0G, hc0J, hcD⟩

/-- Household `i`'s proportional share of fund `f` (uniform fallback when `H f = 0`). -/
def fundShare (h : I → F → ℝ) (f : F) (i : I) : ℝ :=
  if ∑ k, h k f = 0 then (1 : ℝ) / (Fintype.card I : ℝ) else h i f / ∑ k, h k f

omit [Fintype J] [Fintype F] [Fintype D] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty F]
  [Nonempty G] [DecidableEq D] [DecidableEq G] [DecidableEq J] in
theorem fundShare_nonneg {h : I → F → ℝ} (hh : ∀ i f, 0 ≤ h i f) (f : F) (i : I) :
    0 ≤ fundShare h f i := by
  unfold fundShare
  split_ifs
  · positivity
  · exact div_nonneg (hh i f) (Finset.sum_nonneg (fun k _ => hh k f))

omit [Fintype J] [Fintype F] [Fintype D] [Fintype G] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J] in
theorem fundShare_sum (h : I → F → ℝ) (f : F) : ∑ i, fundShare h f i = 1 := by
  unfold fundShare
  by_cases h0 : ∑ k, h k f = 0
  · simp only [h0, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_one_div_cancel hI
  · simp only [h0, ite_false]
    rw [← Finset.sum_div, div_self h0]

/-- End-of-period effective ownership of enterprise `j` by household `i`, combining
fund-intermediated ownership acquired through voluntary contributions with unsold founding shares. -/
def θEnd (θ : I → J → ℝ) (h : I → F → ℝ) (u : F → FundPlan J D G) (i : I) (j : J) : ℝ :=
  (∑ f, fundShare h f i * ((∑ k, h k f) * (u f).1 j))
    + θ i j * (1 - ∑ f, (∑ k, h k f) * (u f).1 j)

omit [Fintype J] [Fintype D] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J] in
theorem θEnd_nonneg {θ : I → J → ℝ} (hθ : ∀ i j, 0 ≤ θ i j)
    {h : I → F → ℝ} (hh : ∀ i f, 0 ≤ h i f)
    {u : F → FundPlan J D G} (hu : ∀ f j, 0 ≤ (u f).1 j)
    (hclear : ∀ j, ∑ f, (∑ k, h k f) * (u f).1 j ≤ 1) (i : I) (j : J) :
    0 ≤ θEnd θ h u i j := by
  unfold θEnd
  refine add_nonneg (Finset.sum_nonneg (fun f _ => mul_nonneg (fundShare_nonneg hh f i)
    (mul_nonneg (Finset.sum_nonneg (fun k _ => hh k f)) (hu f j))))
    (mul_nonneg (hθ i j) (by linarith [hclear j]))

omit [Fintype J] [Fintype D] [Fintype G] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J] in
theorem θEnd_sum {θ : I → J → ℝ} (hθsum : ∀ j, ∑ i, θ i j = 1)
    (h : I → F → ℝ) (u : F → FundPlan J D G) (j : J) :
    ∑ i, θEnd θ h u i j = 1 := by
  unfold θEnd
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : ∑ f, ∑ i, fundShare h f i * ((∑ k, h k f) * (u f).1 j)
      = ∑ f, (∑ k, h k f) * (u f).1 j := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [← Finset.sum_mul, fundShare_sum h f, one_mul]
  have h2 : ∑ i, θ i j * (1 - ∑ f, (∑ k, h k f) * (u f).1 j)
      = 1 - ∑ f, (∑ k, h k f) * (u f).1 j := by
    rw [← Finset.sum_mul, hθsum j, one_mul]
  rw [h1, h2]
  ring

/-- Period state carrying physical endowment carry-ins `k ≥ 0` and positive enterprise ownership
shares `θ` summing to `1`. -/
structure DynState (I J D G : Type*) [Fintype I] where
  k : I → D × G → ℝ
  hk : ∀ i s, 0 ≤ k i s
  θ : I → J → ℝ
  hθ_pos : ∀ i j, 0 < θ i j
  hθ_sum : ∀ j, ∑ i, θ i j = 1

/-- Update a period economy with carry-in endowments `st.k` and inherited founding shares `st.θ`. -/
def withState (E : OwnershipEconomy I J F D G)
    (hStrong : ∀ i g, ∑ j, E.c₀ j g < E.ω i (E.d₀, g))
    (st : DynState I J D G) : OwnershipEconomy I J F D G :=
  { E with
    ω := fun i => E.ω i + st.k i
    ω_pos := fun i s => by
      show 0 < E.ω i s + st.k i s
      linarith [E.ω_pos i s, st.hk i s]
    θ₀ := st.θ
    θ₀_pos := st.hθ_pos
    θ₀_sum := st.hθ_sum
    funded₀ := fun i g => by
      show ∑ j, st.θ i j * E.c₀ j g < E.ω i (E.d₀, g) + st.k i (E.d₀, g)
      have hθ1 : ∀ j, st.θ i j ≤ 1 := fun j => by
        rw [← st.hθ_sum j]
        exact Finset.single_le_sum (f := fun i' => st.θ i' j)
          (fun i' _ => (st.hθ_pos i' j).le) (Finset.mem_univ i)
      have h1 : ∑ j, st.θ i j * E.c₀ j g ≤ ∑ j, E.c₀ j g :=
        Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (E.c₀_nonneg j g) (hθ1 j))
      linarith [hStrong i g, st.hk i (E.d₀, g)] }

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem withState_SQC (E : OwnershipEconomy I J F D G)
    (hStrong : ∀ i g, ∑ j, E.c₀ j g < E.ω i (E.d₀, g))
    (st : DynState I J D G) (hss : SQC E) : SQC (withState E hStrong st) := hss

/-- Chosen equilibrium at period `t` given state `st`. -/
def eqAt (E : ℕ → OwnershipEconomy I J F D G) (hss : ∀ t, SQC (E t))
    (hStrong : ∀ t i g, ∑ j, (E t).c₀ j g < (E t).ω i ((E t).d₀, g))
    (t : ℕ) (st : DynState I J D G) : EqTuple I J F D G :=
  Classical.choose (exists_integrated_eq (withState (E t) (hStrong t) st)
    (withState_SQC (E t) (hStrong t) st (hss t)))

omit [Nonempty I] in
theorem eqAt_spec (E : ℕ → OwnershipEconomy I J F D G) (hss : ∀ t, SQC (E t))
    (hStrong : ∀ t i g, ∑ j, (E t).c₀ j g < (E t).ω i ((E t).d₀, g))
    (t : ℕ) (st : DynState I J D G) :
    IsIntegratedEq (withState (E t) (hStrong t) st) (eqAt E hss hStrong t st) :=
  Classical.choose_spec (exists_integrated_eq (withState (E t) (hStrong t) st)
    (withState_SQC (E t) (hStrong t) st (hss t)))

/-- Recursive state trajectory carrying both physical storage `Λ` and inherited ownership
with weight `μ ∈ [0, 1)`. -/
def dynPath (E : ℕ → OwnershipEconomy I J F D G) (hss : ∀ t, SQC (E t))
    (hStrong : ∀ t i g, ∑ j, (E t).c₀ j g < (E t).ω i ((E t).d₀, g))
    (Λ : (D × G → ℝ) → D × G → ℝ) (hΛ : ∀ x : D × G → ℝ, (∀ s, 0 ≤ x s) → ∀ s, 0 ≤ Λ x s)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) : ℕ → DynState I J D G
  | 0 => ⟨0, fun _ _ => le_rfl, (E 0).θ₀, (E 0).θ₀_pos, (E 0).θ₀_sum⟩
  | t + 1 =>
    let st := dynPath E hss hStrong Λ hΛ μ hμ0 hμ1 t
    let z := eqAt E hss hStrong t st
    let hz := eqAt_spec E hss hStrong t st
    { k := fun i => Λ (z.2.1 i)
      hk := fun i => hΛ (z.2.1 i) (hz.2.2.2.2.1 i).1
      θ := fun i j => (1 - μ) * st.θ i j + μ * θEnd st.θ z.2.2.1 z.2.2.2.2 i j
      hθ_pos := fun i j => by
        have h1 : 0 < (1 - μ) * st.θ i j := mul_pos (by linarith) (st.hθ_pos i j)
        have h2 : 0 ≤ μ * θEnd st.θ z.2.2.1 z.2.2.2.2 i j :=
          mul_nonneg hμ0 (θEnd_nonneg (fun i' j' => (st.hθ_pos i' j').le)
            (fun i' f => (hz.2.2.2.2.1 i').2.1 f)
            (fun f j' => (hz.2.2.1 f).1.1 j') hz.2.2.2.2.2.2.1 i j)
        linarith
      hθ_sum := fun j => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, st.hθ_sum j,
          θEnd_sum st.hθ_sum z.2.2.1 z.2.2.2.2 j]
        ring }

/-- **Infinite-horizon integrated dynamic path with physical storage and endogenous ownership
inheritance:** for every sequence of integrated economies with strong call funding, every
non-negative storage map `Λ`, and every ownership-inheritance weight `μ ∈ [0, 1)`, there is an
infinite sequence of period states `(k t, θ t)` and full integrated equilibria `z t` linked
date by date through both physical carry-over and fund-intermediated ownership evolution. -/
theorem integrated_dynamic_path
    (E : ℕ → OwnershipEconomy I J F D G) (hss : ∀ t, SQC (E t))
    (hStrong : ∀ t i g, ∑ j, (E t).c₀ j g < (E t).ω i ((E t).d₀, g))
    (Λ : (D × G → ℝ) → D × G → ℝ) (hΛ : ∀ x : D × G → ℝ, (∀ s, 0 ≤ x s) → ∀ s, 0 ≤ Λ x s)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ (st : ℕ → DynState I J D G) (z : ℕ → EqTuple I J F D G),
      (st 0).k = 0 ∧ (st 0).θ = (E 0).θ₀ ∧
      (∀ t, IsIntegratedEq (withState (E t) (hStrong t) (st t)) (z t)) ∧
      (∀ t i, (st (t + 1)).k i = Λ ((z t).2.1 i)) ∧
      (∀ t i j, (st (t + 1)).θ i j
        = (1 - μ) * (st t).θ i j + μ * θEnd (st t).θ (z t).2.2.1 (z t).2.2.2.2 i j) := by
  let st := dynPath E hss hStrong Λ hΛ μ hμ0 hμ1
  exact ⟨st, fun t => eqAt E hss hStrong t (st t), rfl, rfl,
    fun t => eqAt_spec E hss hStrong t (st t), fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Concrete physical carry-over map: fraction `(1 - δ)` of date-`d₁` holdings of good `g`
arrives as date-`d₀` endowment in the next period. -/
def storeCarry (d₀ d₁ : D) (g : G) (δ : ℝ) (x : D × G → ℝ) : D × G → ℝ :=
  fun s => if s = (d₀, g) then (1 - δ) * x (d₁, g) else 0

omit [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq J] in
theorem storeCarry_nonneg (d₀ d₁ : D) (g : G) {δ : ℝ} (hδ : δ ≤ 1)
    (x : D × G → ℝ) (hx : ∀ s, 0 ≤ x s) (s : D × G) : 0 ≤ storeCarry d₀ d₁ g δ x s := by
  unfold storeCarry
  split_ifs
  · exact mul_nonneg (by linarith) (hx _)
  · exact le_rfl

end InfiniteDynamic

/-! ### Part 3: Sharp efficiency boundary of the integrated economy -/

section EfficiencyBoundary

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq J] in
/-- **First Welfare Theorem for the integrated economy (positive boundary):**
if an integrated equilibrium `(pv, x, h, y, u)` clears physical goods with equality at `p = pg pv`
and households are also optimal on their single intertemporal value budgets `val p x' ≤ val p (x i)`
(aligned shadow prices across dates), then no physically feasible consumption and production
reallocation `(x', y')` (holding equilibrium reserves `R` fixed) can Pareto-dominate `x`. -/
theorem integrated_first_welfare (E : OwnershipEconomy I J F D G)
    (hmono : ∀ i (x x' : D × G → ℝ), (∀ s, x s ≤ x' s) → (∃ s, x s < x' s) → E.U i x < E.U i x')
    {pv : ((D × G) ⊕ J) → ℝ}
    {x : I → D × G → ℝ} {h : I → F → ℝ} {y : J → D × G → ℝ} {u : F → FundPlan J D G}
    (hp_pos : ∀ s, 0 < pg pv s)
    (hy_opt : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val (pg pv) y' ≤ val (pg pv) (y j))
    (hsingle : ∀ i (x' : D × G → ℝ), (∀ s, 0 ≤ x' s) →
      val (pg pv) x' ≤ val (pg pv) (x i) → E.U i x' ≤ E.U i (x i))
    (hex0 : ∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, (∑ i, h i f) * (u f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
    (hexD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
      = (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g)
    {x' : I → D × G → ℝ} {y' : J → D × G → ℝ}
    (hx'0 : ∀ i s, 0 ≤ x' i s) (hy' : ∀ j, y' j ∈ E.Y j)
    (hfeas0 : ∀ g, (∑ i, x' i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, (∑ i, h i f) * (u f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y' j (E.d₀, g))
    (hfeasD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x' i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y' j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g)
    (hweak : ∀ i, E.U i (x i) ≤ E.U i (x' i)) :
    ¬∃ i₀, E.U i₀ (x i₀) < E.U i₀ (x' i₀) := by
  rintro ⟨i₀, hstrict⟩
  set p := pg pv
  set R : F → D → G → ℝ := fun f d g => (∑ i, h i f) * (u f).2.1 d g
  have hge : ∀ i, val p (x i) ≤ val p (x' i) := by
    intro i
    by_contra hlt
    push Not at hlt
    let s0 : D × G := (E.d₀, Classical.arbitrary G)
    let δ := (val p (x i) - val p (x' i)) / p s0
    have hδ : 0 < δ := div_pos (by linarith) (hp_pos s0)
    let x'' := x' i + δ • Pi.single s0 (1 : ℝ)
    have hx''0 : ∀ s, 0 ≤ x'' s := fun s => by
      simp only [x'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith [hx'0 i s]
    have hval'' : val p x'' = val p (x i) := by
      have h1 : val p x'' = val p (x' i) + δ * p s0 := by
        rw [DynamicEconomy.val_add, DynamicEconomy.val_smul, DynamicEconomy.val_single]
      rw [h1, div_mul_cancel₀ _ (hp_pos s0).ne']
      ring
    have hU : E.U i (x' i) < E.U i x'' :=
      hmono i (x' i) x'' (fun s => by
        simp only [x'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith) ⟨s0, by simp [x'', hδ]⟩
    have hle := hsingle i x'' hx''0 hval''.le
    linarith [hweak i]
  have hgt : val p (x i₀) < val p (x' i₀) := by
    by_contra hle
    push Not at hle
    have := hsingle i₀ (x' i₀) (hx'0 i₀) hle
    linarith
  have hsum_lt : ∑ i, val p (x i) < ∑ i, val p (x' i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨i₀, Finset.mem_univ i₀, hgt⟩
  have hval_split : ∀ (z : I → D × G → ℝ),
      ∑ i, val p (z i) = (∑ g, p (E.d₀, g) * ∑ i, z i (E.d₀, g))
        + ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ i, z i (d, g) := by
    intro z
    have h1 : ∀ i, val p (z i) = vd p E.d₀ (z i) + ∑ d ∈ E.laterDates, vd p d (z i) := fun i => by
      rw [← sum_vd]
      have hpart : (Finset.univ : Finset D) = insert E.d₀ E.laterDates := by
        ext d; simp [OwnershipEconomy.laterDates]; tauto
      have hnot : E.d₀ ∉ E.laterDates := by simp [OwnershipEconomy.laterDates]
      rw [hpart, Finset.sum_insert hnot]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
    congr 1
    · unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
  have hval_y : ∀ (z : J → D × G → ℝ),
      ∑ j, val p (z j) = (∑ g, p (E.d₀, g) * ∑ j, z j (E.d₀, g))
        + ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ j, z j (d, g) := by
    intro z
    have h1 : ∀ j, val p (z j) = vd p E.d₀ (z j) + ∑ d ∈ E.laterDates, vd p d (z j) := fun j => by
      rw [← sum_vd]
      have hpart : (Finset.univ : Finset D) = insert E.d₀ E.laterDates := by
        ext d; simp [OwnershipEconomy.laterDates]; tauto
      have hnot : E.d₀ ∉ E.laterDates := by simp [OwnershipEconomy.laterDates]
      rw [hpart, Finset.sum_insert hnot]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    congr 1
    · unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
  have hres0 : ∑ g, p (E.d₀, g) * ∑ i, x' i (E.d₀, g)
        + ∑ g, p (E.d₀, g) * ∑ f, ∑ d ∈ E.laterDates, R f d g
      ≤ (∑ g, p (E.d₀, g) * ∑ i, E.ω i (E.d₀, g))
        + ∑ g, p (E.d₀, g) * ∑ j, y' j (E.d₀, g) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
      mul_le_mul_of_nonneg_left (hfeas0 g) (hp_pos (E.d₀, g)).le)
    simp only [mul_add, Finset.sum_add_distrib] at h
    exact h
  have hresD : ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ i, x' i (d, g)
      ≤ (∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ i, E.ω i (d, g))
        + (∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ j, y' j (d, g))
        + ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ f, R f d g := by
    have h := Finset.sum_le_sum (s := E.laterDates) (fun d hd =>
      Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
        mul_le_mul_of_nonneg_left (hfeasD d (E.mem_laterDates.1 hd) g) (hp_pos (d, g)).le))
    simp only [mul_add, Finset.sum_add_distrib] at h
    exact h
  have heq0 : ∑ g, p (E.d₀, g) * ∑ i, x i (E.d₀, g)
        + ∑ g, p (E.d₀, g) * ∑ f, ∑ d ∈ E.laterDates, R f d g
      = (∑ g, p (E.d₀, g) * ∑ i, E.ω i (E.d₀, g))
        + ∑ g, p (E.d₀, g) * ∑ j, y j (E.d₀, g) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => congrArg (p (E.d₀, g) * ·) (hex0 g))
    simp only [mul_add, Finset.sum_add_distrib] at h
    exact h
  have heqD : ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ i, x i (d, g)
      = (∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ i, E.ω i (d, g))
        + (∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ j, y j (d, g))
        + ∑ d ∈ E.laterDates, ∑ g, p (d, g) * ∑ f, R f d g := by
    have h := Finset.sum_congr (s₁ := E.laterDates) rfl (fun d hd =>
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ =>
        congrArg (p (d, g) * ·) (hexD d (E.mem_laterDates.1 hd) g)))
    simp only [mul_add, Finset.sum_add_distrib] at h
    exact h
  have hy_sum : ∑ j, val p (y' j) ≤ ∑ j, val p (y j) :=
    Finset.sum_le_sum (fun j _ => (hy_opt j).2 (y' j) (hy' j))
  have hval_x := hval_split x
  have hval_x' := hval_split x'
  have hval_y_eq := hval_y y
  have hval_y'_eq := hval_y y'
  linarith

/-! ### Negative efficiency boundary: concrete integrated economy where date-by-date budgets fail efficiency -/

def ineffU (i : Bool) (x : Bool × Unit → ℝ) : ℝ :=
  if i then 3 * x (false, ()) + x (true, ()) else x (false, ()) + 3 * x (true, ())

theorem ineffU_mono (i : Bool) (x x' : Bool × Unit → ℝ)
    (hle : ∀ s, x s ≤ x' s) (hlt : ∃ s, x s < x' s) : ineffU i x < ineffU i x' := by
  obtain ⟨⟨d, ⟨⟩⟩, hs⟩ := hlt
  unfold ineffU
  cases i <;> cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    linarith [hle (false, ()), hle (true, ())]

def ineffEconomy : OwnershipEconomy Bool Unit Unit Bool Unit where
  d₀ := false
  U := ineffU
  U_cont := fun i => by
    unfold ineffU
    cases i
    · simp only [Bool.false_eq_true, ite_false]
      exact (continuous_apply (false, ())).add (continuous_const.mul (continuous_apply (true, ())))
    · simp only [ite_true]
      exact (continuous_const.mul (continuous_apply (false, ()))).add (continuous_apply (true, ()))
  U_qc := fun i r x hx y hy a b ha hb hab => by
    refine ⟨Set.mem_univ _, ?_⟩
    have hlin : ineffU i (a • x + b • y) = a * ineffU i x + b * ineffU i y := by
      unfold ineffU; cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith
  ω := fun i s => if i then (if s.1 then 10 else 2) else (if s.1 then 2 else 10)
  ω_pos := fun i ⟨d, _⟩ => by cases i <;> cases d <;> norm_num
  θ₀ := fun _ _ => 1 / 2
  θ₀_pos := fun _ _ => by norm_num
  θ₀_sum := fun _ => by norm_num
  Y := fun _ => {(0 : Bool × Unit → ℝ)}
  Y_compact := fun _ => isCompact_singleton
  Y_convex := fun _ => convex_singleton _
  Y_zero := fun _ => rfl
  c₀ := fun _ _ => 0
  Y_call₀ := fun _ y hy _ => by rw [Set.mem_singleton_iff.1 hy]; norm_num
  funded₀ := fun i _ => by
    cases i <;> (simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]; norm_num)
  Y_op := fun _ y hy _ _ => ⟨y, hy, fun _ _ => rfl, fun _ => by rw [Set.mem_singleton_iff.1 hy]; rfl⟩
  K := fun _ => 2
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
  βe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 4
  Lfal := fun _ _ _ => 1 / 4
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hfilt]; norm_num
  γ := fun i _ _ => if i then 0 else 1
  γ_nonneg := fun i _ _ => by cases i <;> norm_num
  γ_sum := fun _ _ => by simp
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

/-- Alternative physically feasible allocation using `R' = 3` units of storage:
household `false` gets `(0, 15)` (utility `45`), household `true` gets `(9, 0)` (utility `27`). -/
def ineffSwap (i : Bool) : Bool × Unit → ℝ :=
  fun s => if i then (if s.1 then 0 else 9) else (if s.1 then 15 else 0)

/-- **Negative efficiency boundary:** in `ineffEconomy`, even with physical reserve storage
inside the fund, EVERY integrated equilibrium is strictly Pareto-dominated by `ineffSwap`
(using the same endowments and `3` units of physical storage), because date-by-date budgets
prevent household `true` from borrowing against its date-`true` endowment. -/
theorem integrated_date_budgets_inefficient
    (z : EqTuple Bool Unit Unit Bool Unit) (hz : IsIntegratedEq ineffEconomy z) :
    (∀ i s, 0 ≤ ineffSwap i s) ∧
    ((∑ i : Bool, ineffSwap i (false, ())) + 3 = ∑ i : Bool, ineffEconomy.ω i (false, ())) ∧
    ((∑ i : Bool, ineffSwap i (true, ())) = (∑ i : Bool, ineffEconomy.ω i (true, ())) + 3) ∧
    (∀ i : Bool, ineffEconomy.U i (z.2.1 i) < ineffEconomy.U i (ineffSwap i)) := by
  set pv := z.1
  set x := z.2.1
  set h := z.2.2.1
  set y := z.2.2.2.1
  set u := z.2.2.2.2
  have hpv : pv ∈ PFin Bool Unit Unit false := hz.1
  have hlater : ineffEconomy.laterDates = {true} := by decide
  have hret : retrFin ineffEconomy.d₀ pv = pv := retrFin_fix ineffEconomy.d₀ pv hpv
  have hy0 : y () = 0 := Set.mem_singleton_iff.1 (hz.2.1 ()).1
  have hp1_raw : pv (Sum.inl (true, ())) = 1 := by
    have h := (hpv.2 true (by decide)).2
    simpa [blockD] using h
  have hp1 : pg pv (true, ()) = 1 := hp1_raw
  have hval_true : ∀ f : Unit → ℝ, val (blockD pv true) f = f () := fun f => by
    simp [val, blockD, hp1_raw]
  have hval_false : ∀ f : Unit → ℝ, val (blockD pv false) f = pg pv (false, ()) * f () := fun f => by
    simp [val, blockD, pg]
  have hvd_true : ∀ z : Bool × Unit → ℝ, vd (pg pv) true z = z (true, ()) := fun z => by
    simp [vd, hp1]
  have hvd_false : ∀ z : Bool × Unit → ℝ, vd (pg pv) false z = pg pv (false, ()) * z (false, ()) := fun z => by
    simp [vd]
  have hp0v : pg pv (false, ()) + ve pv () = 1 := by
    have h := hpv.1.2
    rw [Fintype.sum_sum_type] at h
    simpa [block0, pg, ve, ineffEconomy] using h
  have hsm := strict_monotone_clearing ineffEconomy ineffU_mono hpv
    (fun j d hd => (hz.2.1 j).2.2.2 d hd)
    hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2
  have hv_nn : 0 ≤ ve pv () := (PFin_nonneg hpv).2 ()
  -- Step 1: With Y = {0}, enterprise acquisition price v () must be 0
  have hv0 : ve pv () = 0 := by
    rcases hv_nn.lt_or_eq with hvpos | hveq
    · exfalso
      have huf := (hz.2.2.1 ()).1
      set α := (u ()).1 ()
      set r := (u ()).2.1 true ()
      set σ := (u ()).2.2
      have hsum : α + r = 2 := by
        have hs := huf.2.2.2.2.1
        rw [hlater] at hs
        simpa [α, r, ineffEconomy] using hs
      let uStar : FundPlan Unit Bool Unit :=
        (fun _ => 0, fun d _ => if d then 2 else 0, 1)
      have huStar : uStar ∈ ineffEconomy.fundFeas () pv := by
        refine ⟨fun _ => le_rfl, fun d _ => by cases d <;> simp [uStar], fun _ => rfl,
          ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => ?_, fun d hd => ?_⟩
        · rw [hlater]; simp [uStar, ineffEconomy]
        · rw [hlater, Finset.mem_singleton] at hd; subst hd
          unfold OwnershipEconomy.icRes
          rw [hret, hval_true, hval_true]
          change (1 - (1 : ℝ)) * (1 / 4 + 1 / 2) - 1 / 2 ≤ 0
          norm_num
        · rw [hlater, Finset.mem_singleton] at hd; subst hd
          unfold OwnershipEconomy.resRes
          rw [hret, hval_true, hval_true, hval_true]
          change (1 / 4 : ℝ) + (1 - 1) * (1 / 4) - 2 ≤ 0
          norm_num
      have hopt := (hz.2.2.1 ()).2.1 uStar huStar
      have hvd1 : vd (pg pv) true (y ()) = 0 := by rw [hy0, hvd_true]; rfl
      have hd0 : ineffEconomy.d₀ = false := rfl
      have hobj_u : ineffEconomy.fundObj () pv y (u ())
          = r * (1 - pg pv (false, ())) - α * ve pv () + σ / 8 := by
        unfold OwnershipEconomy.fundObj
        rw [hret, hlater, hd0]
        simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1,
          max_self, mul_zero, zero_add, hval_true, hval_false]
        change r - (ve pv () * α + pg pv (false, ()) * r)
          + ((1 - σ / 2) * (1 / 4) - (1 - σ) * (1 / 4)) = _
        ring
      have hobj_star : ineffEconomy.fundObj () pv y uStar
          = 2 * (1 - pg pv (false, ())) + 1 / 8 := by
        unfold OwnershipEconomy.fundObj
        rw [hret, hlater, hd0]
        simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1,
          max_self, mul_zero, zero_add, hval_true, hval_false]
        change (2 : ℝ) - (ve pv () * 0 + pg pv (false, ()) * 2)
          + ((1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4)) = _
        ring
      rw [hobj_u, hobj_star] at hopt
      have hα0 : 0 ≤ α := huf.1 ()
      have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
      have hαeq : α = 0 := by nlinarith
      have hcomp := hsm.2.2.2.1 ()
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hcomp
      change ve pv () * (1 - (∑ i : Bool, h i ()) * α) = 0 at hcomp
      rw [hαeq, mul_zero, sub_zero, mul_one] at hcomp
      exact hvpos.ne' hcomp
    · exact hveq.symm
  have hp0 : pg pv (false, ()) = 1 := by linarith
  -- Step 2: Bound both equilibrium utilities directly from date budgets
  set r := (u ()).2.1 true ()
  set σ := (u ()).2.2
  have huf := (hz.2.2.1 ()).1
  have hr_ge : 1 / 4 ≤ r := by
    have hr := huf.2.2.2.2.2.2 true (by rw [hlater]; simp)
    unfold OwnershipEconomy.resRes at hr
    rw [hret, hval_true, hval_true, hval_true] at hr
    have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
    change (1 / 4 : ℝ) + (1 - σ) * (1 / 4) - r ≤ 0 at hr
    nlinarith
  have hσ0 : 0 ≤ σ := huf.2.2.2.1.1
  have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
  have hq_eq : ve pv () * (u ()).1 () + ∑ d ∈ ineffEconomy.laterDates,
      val (blockD pv false) ((u ()).2.1 d) = r := by
    rw [hlater, Finset.sum_singleton, hval_false, hv0, hp0]
    change 0 * (u ()).1 () + 1 * r = r
    ring
  have hh0_nn : 0 ≤ h false () := (hz.2.2.2.2.1 false).2.1 ()
  have hh1_nn : 0 ≤ h true () := (hz.2.2.2.2.1 true).2.1 ()
  have hx0_nn : 0 ≤ x false (false, ()) := (hz.2.2.2.2.1 false).1 (false, ())
  have hx1_nn : 0 ≤ x true (false, ()) := (hz.2.2.2.2.1 true).1 (false, ())
  have hb0_f : x false (false, ()) + r * h false () ≤ 10 := by
    have hb := (hz.2.2.2.2.1 false).2.2.1
    change vd (pg pv) false (x false) + ∑ f : Unit, ((∑ j : Unit, ve pv j * (u f).1 j)
          + ∑ d ∈ ineffEconomy.laterDates, val (blockD pv false) ((u f).2.1 d)) * h false f
        ≤ vd (pg pv) false (ineffEconomy.ω false)
          + ∑ j : Unit, ineffEconomy.θ₀ false j * (ve pv j + vd (pg pv) false (y j)) at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb
    rw [hq_eq, hvd_false, hvd_false, hvd_false, hy0, hp0, hv0] at hb
    change 1 * x false (false, ()) + r * h false () ≤ 1 * 10 + (1 / 2) * (0 + 1 * 0) at hb
    linarith
  have hb0_t : x true (false, ()) + r * h true () ≤ 2 := by
    have hb := (hz.2.2.2.2.1 true).2.2.1
    change vd (pg pv) false (x true) + ∑ f : Unit, ((∑ j : Unit, ve pv j * (u f).1 j)
          + ∑ d ∈ ineffEconomy.laterDates, val (blockD pv false) ((u f).2.1 d)) * h true f
        ≤ vd (pg pv) false (ineffEconomy.ω true)
          + ∑ j : Unit, ineffEconomy.θ₀ true j * (ve pv j + vd (pg pv) false (y j)) at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb
    rw [hq_eq, hvd_false, hvd_false, hvd_false, hy0, hp0, hv0] at hb
    change 1 * x true (false, ()) + r * h true () ≤ 1 * 2 + (1 / 2) * (0 + 1 * 0) at hb
    linarith
  have hb1_t : x true (true, ()) ≤ 10 + r * h true () := by
    have hb := (hz.2.2.2.2.1 true).2.2.2.1 true (by decide)
    change vd (pg pv) true (x true) ≤ vd (pg pv) true (ineffEconomy.ω true)
        + ∑ f : Unit, ((∑ k : Bool, h k f) * ineffEconomy.γ true f true *
            ((1 - ineffEconomy.βe f (u f).2.2) * val (blockD pv true) (ineffEconomy.Lhon f true))
          + h true f * ((∑ j : Unit, (u f).1 j * vd (pg pv) true (y j))
            + (val (blockD pv true) ((u f).2.1 true)
              - (1 - ineffEconomy.βe f (u f).2.2) * val (blockD pv true) (ineffEconomy.Lhon f true)
              - ineffEconomy.αe f (u f).2.2 * val (blockD pv true) (ineffEconomy.Lfal f true)))) at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb
    rw [hvd_true, hvd_true, hvd_true, hval_true, hval_true, hval_true, hy0] at hb
    change x true (true, ()) ≤ 10 + ((∑ k : Bool, h k ()) * 0 * ((1 - σ / 2) * (1 / 4))
      + h true () * ((u ()).1 () * 0 + (r - (1 - σ / 2) * (1 / 4) - (1 - σ) * (1 / 4)))) at hb
    nlinarith
  have hb1_f : x false (true, ()) ≤ 2 + r * h false () + h true () * (1 / 4) := by
    have hb := (hz.2.2.2.2.1 false).2.2.2.1 true (by decide)
    change vd (pg pv) true (x false) ≤ vd (pg pv) true (ineffEconomy.ω false)
        + ∑ f : Unit, ((∑ k : Bool, h k f) * ineffEconomy.γ false f true *
            ((1 - ineffEconomy.βe f (u f).2.2) * val (blockD pv true) (ineffEconomy.Lhon f true))
          + h false f * ((∑ j : Unit, (u f).1 j * vd (pg pv) true (y j))
            + (val (blockD pv true) ((u f).2.1 true)
              - (1 - ineffEconomy.βe f (u f).2.2) * val (blockD pv true) (ineffEconomy.Lhon f true)
              - ineffEconomy.αe f (u f).2.2 * val (blockD pv true) (ineffEconomy.Lfal f true)))) at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb
    rw [hvd_true, hvd_true, hvd_true, hval_true, hval_true, hval_true, hy0] at hb
    have hH : ∑ k : Bool, h k () = h false () + h true () := by simp [add_comm]
    rw [hH] at hb
    change x false (true, ()) ≤ 2 + ((h false () + h true ()) * 1 * ((1 - σ / 2) * (1 / 4))
      + h false () * ((u ()).1 () * 0 + (r - (1 - σ / 2) * (1 / 4) - (1 - σ) * (1 / 4)))) at hb
    nlinarith
  have hh1_le8 : h true () ≤ 8 := by nlinarith
  refine ⟨fun i ⟨d, _⟩ => by cases i <;> cases d <;> simp [ineffSwap], ?_, ?_, fun i => ?_⟩
  · simp only [Fintype.sum_bool]
    change (9 + 0 : ℝ) + 3 = 2 + 10
    norm_num
  · simp only [Fintype.sum_bool]
    change (0 + 15 : ℝ) = (10 + 2) + 3
    norm_num
  · cases i
    · change x false (false, ()) + 3 * x false (true, ()) < 0 + 3 * 15
      nlinarith
    · change 3 * x true (false, ()) + x true (true, ()) < 3 * 9 + 0
      nlinarith

end EfficiencyBoundary

end DynamicIntegratedEconomy

#print axioms DynamicIntegratedEconomy.spread_finset
#print axioms DynamicIntegratedEconomy.strict_debt_default_of_dispersion
#print axioms DynamicIntegratedEconomy.integrated_operator_prefers_ownership
#print axioms DynamicIntegratedEconomy.integrated_investor_prefers_debt
#print axioms DynamicIntegratedEconomy.integrated_equilibrium_debt_comparison
#print axioms DynamicIntegratedEconomy.integrated_dynamic_path
#print axioms DynamicIntegratedEconomy.integrated_first_welfare
#print axioms DynamicIntegratedEconomy.integrated_date_budgets_inefficient
