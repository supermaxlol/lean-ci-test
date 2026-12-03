import PooledLoop
import LogHorizon

/-! Stage 686 (draft): forward-looking households inside the loop.

In stages 678–685 households save the fraction `γ/(1+γ)` of their resources, with `γ` supplied by the setup
(the one-period-ahead household of 509/510). Stages 670/671 show that a log household planning `n` further periods
with discount `β`, facing ANY path of prices (671), holds the same portfolio `z*` and consumes the fraction
`1/(1 + β a n)` of wealth, `a n = 1 + β + … + βⁿ`; for `β < 1` the rate tends to `1 − β` (670 `rate_limit`).
So the loop is a forward-looking one exactly when the date-`t` setup uses `γ = β a (n_t)`, the horizon left.

- `fwd β n = β a n`: the forward-looking saving propensity.
- `Forward P β N`: at date `t` the setup's `γ_h` is `fwd β_h (N_h − t)` (horizon `N_h`; after it the household is
  replaced by a one-period-ahead successor, rate `β`).
- `Stationary P β`: infinite horizon, `γ_h = β_h/(1 − β_h)`.

(i)   `dpath_exists_unique`: with date-dependent setups (any dated family, in particular `Forward` ones) there is
      exactly one path of savings and installed holdings for every sequence of states.
(ii)  `consumes_forward`: along a `Forward` path, every household consumes exactly 670/671's optimal fraction
      `1/(1 + β a (N − t))` of its resources at every date.
(iii) `stationary_saves`: with infinite horizons each household saves exactly `β_h` times its resources.

Because 671's rate does not depend on prices, no within-period fixed point is needed: the temporary-equilibrium
path IS the forward-looking path (log utility). This is the "homogeneity" case of the plan.
Not claimed: non-log felicity in the loop (676 makes the rate depend on prices through the certainty equivalent `m`,
a function-space fixed point, OPEN); households foreseeing pool transfers and claim receipts (their resources
include them, as before); that 671's optimality survives wealth that includes those unforeseen transfers is
argued on paper (log wealth enters only through `log W`, so the rate is unchanged).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForwardLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Forward-looking saving propensity with `n` further periods (670). -/
def fwd (β : ℝ) (n : ℕ) : ℝ := β * LogHorizon.a β n

lemma fwd_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < fwd β n :=
  mul_pos hβ (lt_of_lt_of_le one_pos (LogHorizon.one_le_a hβ.le n))

/-- Dated setups with forward-looking saving. -/
def Forward (P : ℕ → (J → ℝ) → Setup Sx J Hh) (β : Hh → ℝ) (N : Hh → ℕ) : Prop :=
  ∀ t X h, (P t X).γ h = fwd (β h) (N h - t)

/-- Dated setups with infinite-horizon saving. -/
def Stationary (P : ℕ → (J → ℝ) → Setup Sx J Hh) (β : Hh → ℝ) : Prop :=
  ∀ t X h, (P t X).γ h = β h / (1 - β h)

/-- (i) Exactly one path with dated setups. -/
theorem dpath_exists_unique [Nonempty Hh] {P : ℕ → (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
      (Pa 0 = p0 ∧ ∀ t, PStep (P t) d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, PStep (P t) d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (n : ℕ) => pstep_exists (P n) d p.2.1 (ω n)
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, pstep_pos hd1 p.2.2 (hf p n)⟩) t
  have hstep : ∀ t, PStep (P t) d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact pstep_unique (g n).2.1 h1 (hstep n)

/-- (ii) Along a forward-looking path every household consumes 670's optimal fraction. -/
theorem consumes_forward {P : ℕ → (J → ℝ) → Setup Sx J Hh} {β : Hh → ℝ} {N : Hh → ℕ}
    (hF : Forward P β N) (hβ : ∀ h, 0 < β h) {d : J → ℝ} {t : ℕ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : PStep (P t) d p s p') :
    ∃ q u, Eqm (eco (P t (Xc p.2))) p.1 q u ∧ ∀ h,
      final2 (P t (Xc p.2)) p.2 q u h s - p'.1 h =
        final2 (P t (Xc p.2)) p.2 q u h s / (1 + fwd (β h) (N h - t)) := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  refine ⟨q, u, e, fun h => ?_⟩
  rw [hS h, hF t _ h]
  have h0 := fwd_pos (hβ h) (N h - t)
  have h1 : (1 + fwd (β h) (N h - t)) ≠ 0 := by linarith
  field_simp
  ring

/-- (iii) With infinite horizons each household saves `β` times its resources. -/
theorem stationary_saves {P : ℕ → (J → ℝ) → Setup Sx J Hh} {β : Hh → ℝ} (hS0 : Stationary P β)
    (hβ1 : ∀ h, β h < 1) {d : J → ℝ} {t : ℕ} {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx}
    (hs : PStep (P t) d p s p') :
    ∃ q u, Eqm (eco (P t (Xc p.2))) p.1 q u ∧ ∀ h,
      p'.1 h = β h * final2 (P t (Xc p.2)) p.2 q u h s := by
  obtain ⟨q, u, e, hS, _⟩ := hs
  refine ⟨q, u, e, fun h => ?_⟩
  rw [hS h, hS0 t _ h]
  have h1 : (1 - β h) ≠ 0 := by linarith [hβ1 h]
  have h2 : 1 + β h / (1 - β h) = 1 / (1 - β h) := by field_simp; ring
  rw [h2]
  field_simp

end ForwardLoop

end

#print axioms ForwardLoop.dpath_exists_unique
#print axioms ForwardLoop.consumes_forward
#print axioms ForwardLoop.stationary_saves
