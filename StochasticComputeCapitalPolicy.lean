/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import StochasticProduction
import StochasticOwnerSaving
import CRRAPrecaution
import CRRAComputeHouseholds
import HouseholdPortfolioComputeEquilibrium
import ComputeCapitalTransition
import ComputeReplacementPolicy
import ComputeTechnologyMarkovShocks

/-!
# Stochastic compute capital policy (Stage 1190)

Wave 5 puts the Stage 1186 reproducing economy under finite-state Markov
shocks. Stage 1187 made compute demand a Markov process and Stage 1188
made technology state-contingent; this stage is the policy leg. A
replacement policy is a Markov rule `π s Kc` — investment as a function
of the current shock state and the current stock — the stock steps by
`stepKc tech π s Kc = (1 - δcS tech s) * Kc + π s Kc`, and one unit of
compute claims earns the state-contingent gross return
`grossReturnC p q tech s = 1 - δcS tech s + p / q`, Stage 1182's
`computeReturn` read at the realised depreciation rate.

Quantifier discipline (Wave 5): every claim is tagged *pathwise* (every
history `h : ℕ → S`), *in expectation* (one-step
`StochasticEconomy.expect`), or *statewise*. No almost-sure claim is
made anywhere in this stage. Curvature is written `σ` throughout;
Stage 1111 writes it `γ`, and every citation of Stage 1111 renames it
explicitly (`γ` in this wave is the Stage 1167 compute exponent, which
appears here only inside Stage 1182's `grossReturn` citation).

**Supplied:** the Stage 1188 `TechShock` (kernel, productivity,
depreciation split by state), prices `p q`, discount `β`, curvature
`σ`, the policy `π` or its bounds, and the Stage 1111 `Hyp` packages
for the risky and sure return profiles. Nothing about the shock law
is derived. **Derived:** admissibility of Markov policies, the
stochastic Euler equation for compute claims and its log collapse, the
precautionary replacement buffer and its sign in `σ`, a pathwise
invariant band for the stock, the statewise replacement trichotomy
with the mean-rule shortfall quantified, expected
marginal-utility-weighted portfolio equalisation, and the two
NEGATIVE boundaries below.

* `policy_admissible` (pathwise): a Markov policy composed with any
  admissible stock process is `Admissible` in Stage 1040's sense
  (`markov_admissible`, `admissible_comp`) — it uses only the current
  state and the past. A rule whose date-`t` choice differs on two
  histories agreeing up to `t` is not admissible: future-peeking rules
  are non-implementable, following Stage 1123's "uses only the past".
* `stochastic_euler_compute` (in expectation): with next consumption
  proportional to the realised compute return,
  `c' s' = β * grossReturnC p q tech s' * c`, the Euler equation
  `β * expect P (fun s' => grossReturnC p q tech s' * (c / c' s')) s = 1`
  holds under *every* kernel — the integrand is the constant `1 / β`,
  exactly the mechanism of Stage 1123 `owner_euler`, restated here as
  the goods-capital benchmark. With constant consumption growth `g`
  instead, Euler holds if and only if `g = β * expect P (grossReturnC
  p q tech) s`: the kernel enters only through the mean return. The
  log collapse is Stage 1108 `euler_iff` (saving share `α * β`
  whatever the kernel) and Stage 1178's `savingShare` at `σ = 1`
  equalling `β` at any compute return.
* `precautionary_replacement` (headline, in expectation): this stage
  cashes Stage 1178's `precautionary_bridge`. Facing the risky compute
  return profile `grossReturnC p q tech` under the kernel row
  `tech.P s`, a CRRA household with `σ > 1` saves at least the sure-
  return rate at equal mean (Stage 1111 `precautionary`, curvature
  renamed), `σ < 1` reverses it (`risk_lowers_saving`), and the
  difference times funds `F` is a derived precautionary replacement
  buffer — not a supplied reserve. The sure profile is the constant
  `expect tech.P (grossReturnC p q tech) s`.
* `band_invariant_compute` (pathwise): if `δcS ∈ [δlo, δhi] ⊂ (0, 1)`
  in every state and policy investment is bounded in `[Ilo, Ihi]` with
  `0 ≤ Ilo`, the band `[Ilo / δhi, Ihi / δlo]` is invariant on every
  history: compute capital neither vanishes (when `Ilo > 0`) nor
  explodes. This is the linear-contraction form of Stage 1108's
  `band_invariant` argument and the tightness input for Stage 1195;
  Stage 1108's multiplicative band itself is not cited, since the
  dynamics differ.
* `replacement_policy_trichotomy` (pathwise): Stage 1150 `trichotomy`
  under the policy — at each date the stock is held, shrinks or grows
  exactly as policy investment equals, falls short of, or exceeds
  Stage 1188 `requiredS` at the realised state. A mean-depreciation
  rule investing `δbar * Kc` runs a shortfall of exactly
  `(δcS tech s - δbar) * Kc`, positive exactly in above-mean states:
  the Stage 1188 NEGATIVE quantified at policy level, and the states
  where the precautionary buffer of `precautionary_replacement` is
  doing work.
* `portfolio_under_risk` (in expectation): allocation between goods
  capital at sure gross return `Rg` and compute claims equalises
  *expected* marginal-utility-weighted returns,
  `expect P (fun s' => w s' * Rg) s = expect P (fun s' => w s' *
  grossReturnC p q tech s') s`, equivalently the expected weighted
  return gap is zero. If compute dominates goods in every state the
  weighted compute return is at least the weighted goods return. In
  the degenerate case of a state-independent compute return the
  condition collapses to `Rg = Rc0`, recovering Stage 1182
  `portfolio_optimal`: interior allocation optimal exactly at return
  equalisation.
* `no_statewise_return_equalisation` (NEGATIVE, statewise): when the
  return ranking flips across two states, no single allocation is
  optimal in both — Stage 1182 `corner_characterisation` forces the
  all-goods corner in one state and the all-compute corner in the
  other. The deterministic Stage 1182 equalisation condition survives
  only in the expected weighted form of `portfolio_under_risk`.
* `fixed_replacement_suboptimal` (NEGATIVE, in expectation): a fixed
  saving/replacement rule calibrated to the sure mean return leaves a
  nonnegative precautionary gap for `σ > 1`, strictly positive
  whenever the risky saving rate strictly exceeds the sure rate, and
  the underlying moment gap
  `β * (expect P (grossReturnC p q tech) s) ^ (1 - σ) ≤
   β * ∑ s', tech.P s s' * (grossReturnC p q tech s') ^ (1 - σ)`
  is Stage 1111 `moment_ge` at the compute return. Stage 1111's
  precautionary inequality is weak, so strictness is stated
  conditional on a strict saving-rate gap rather than claimed
  outright; this extends Stage 1177 `fixed_share_suboptimal` from a
  fixed share to a fixed mean-calibrated rule.
* `degenerate_regression` (regression): a constant outflow rate
  recovers the deterministic Stage 1147/1182 transition and return,
  and `δcS` at a fixed state is Stage 1147's `δc` at constant rate
  paths. The stochastic layer contains the deterministic one.

**Built on.** Stage 1040 (`Stochastic`, `expect`, `expect_const`,
`expect_smul`, `expect_mono`, `Admissible`, `markov_admissible`,
`admissible_comp`), Stage 1108 (`euler_iff`), Stage 1111
(`precautionary`, `risk_lowers_saving`, `moment_ge`, `sure`, via
Stage 1178 `precautionary_bridge` and `savingShare`), Stage 1123
(`owner_euler`), Stage 1147 (`δc`), Stage 1150 (`required`,
`shortfall`, `trichotomy`), Stage 1182 (`computeReturn`,
`portfolioValue`, `portfolio_optimal`, `corner_characterisation`),
Stage 1188 (`TechShock`, `δcS`, `requiredS`).

**Status: PARTIAL.** This is a policy characterisation, not a general
equilibrium existence result: prices `p q` and the kernel are
supplied, no equilibrium price process is solved, and optimality is
characterised through the Euler equation and the Stage 1111 saving
rate rather than derived from a Bellman problem for compute wealth
(no such value function exists in the repo yet; the log/proportional
policy is proved Euler-exact under every kernel, and a general
interior-optimal-implies-Euler implication is not claimed). The
precautionary buffer inherits Stage 1111's weak inequality. The
invariant band needs supplied investment bounds; whether an optimal
policy respects them is Stage 1193/1195 territory.

**Not claimed.** Dividends or reserves as insurance. Any number about
real hardware, real depreciation rates or a real economy. A
stationary law for the stock (Stage 1195) or stochastic general
equilibrium (Stage 1196).
-/

namespace StochasticComputeCapitalPolicy

open scoped BigOperators
open Finset
open ComputeTechnologyMarkovShocks

variable {S : Type*} [Fintype S]

/-- A Markov replacement policy: investment as a function of the current
shock state and the current compute stock, `I = π s Kc`. Supplied. -/
def Policy (S : Type*) := S → ℝ → ℝ

/-- One step of compute capital under a policy: the stock leaves through
wear, retirement and obsolescence at the realised state's total rate
(Stage 1188 `δcS`) and receives policy investment. -/
def stepKc (tech : TechShock S) (π : Policy S) (s : S) (Kc : ℝ) : ℝ :=
  (1 - δcS tech s) * Kc + π s Kc

/-- Gross return on compute claims in state `s`: Stage 1182's
`computeReturn` at the realised outflow rate,
`1 - δcS tech s + p / q`. -/
noncomputable def grossReturnC (p q : ℝ) (tech : TechShock S) (s : S) : ℝ :=
  HouseholdPortfolioComputeEquilibrium.computeReturn (δcS tech s) p q

/-- Compute capital along a history under a Markov policy. Pathwise
object; no law on histories is used. -/
def pathKc (tech : TechShock S) (π : Policy S) (h : ℕ → S) (Kc0 : ℝ) : ℕ → ℝ
  | 0 => Kc0
  | n + 1 => stepKc tech π (h n) (pathKc tech π h Kc0 n)

omit [Fintype S] in
/-- **Markov policies are admissible; future-peeking rules are not.**
A policy reading only the current state and an admissible stock process
is `Admissible` (Stage 1040). A rule whose date-`t` choice differs on
two histories agreeing up to `t` is not admissible. -/
theorem policy_admissible (π : Policy S) (κ : ℕ → (ℕ → S) → ℝ)
    (hκ : StochasticEconomy.Admissible κ) :
    StochasticEconomy.Admissible (fun t h => π (h t) (κ t h)) ∧
    ∀ (pit : ℕ → (ℕ → S) → ℝ) (t : ℕ) (h h' : ℕ → S),
      (∀ u ≤ t, h u = h' u) → pit t h ≠ pit t h' →
      ¬ StochasticEconomy.Admissible pit := by
  refine ⟨?_, fun pit t h h' hagree hne hAdm => hne (hAdm t h h' hagree)⟩
  exact StochasticEconomy.admissible_comp
    (StochasticEconomy.markov_admissible (S := S) (A := S) (fun _ s => s))
    hκ (fun _ s k => π s k)

/-- **Stochastic Euler equation for compute claims, and the log
collapse.** Proportional next consumption makes the Euler integrand
constant, so Euler holds under every kernel (the Stage 1123
`owner_euler` mechanism, restated for goods capital as benchmark);
constant consumption growth `g` satisfies Euler iff
`g = β * expect P (grossReturnC p q tech) s`. Log utility collapses to
the kernel-independent share `α * β` (Stage 1108 `euler_iff`) and
Stage 1178's saving share at `σ = 1` is `β` at any compute return. -/
theorem stochastic_euler_compute (tech : TechShock S) (p q β c : ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 < q)
    (Z : S → ℝ) (δ α k sh : ℝ) (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1)
    (hα : 0 < α) (hk : 0 < k) (hsh0 : 0 < sh) (hsh1 : sh < 1) (s : S) :
    β * StochasticEconomy.expect tech.P
        (fun s' => grossReturnC p q tech s' *
          (c / (β * grossReturnC p q tech s' * c))) s = 1 ∧
    (∀ g : ℝ, 0 < g →
      (β * StochasticEconomy.expect tech.P
          (fun s' => grossReturnC p q tech s' * (c / (g * c))) s = 1 ↔
        g = β * StochasticEconomy.expect tech.P (grossReturnC p q tech) s)) ∧
    (let k' := β * StochasticOwnerSaving.wealth δ α (Z s) k
     β * StochasticEconomy.expect tech.P
       (fun s' => StochasticOwnerSaving.ret δ α (Z s') k' *
         ((1 - β) * StochasticOwnerSaving.wealth δ α (Z s) k) /
           ((1 - β) * StochasticOwnerSaving.wealth δ α (Z s') k')) s = 1) ∧
    (1 / ((1 - sh) * FactorPrices.output (Z s) α k 1) =
        β * StochasticEconomy.expect tech.P
          (fun s' => FactorPrices.rent (Z s') α
              (StochasticProduction.next (Z s) α sh k) 1 /
            ((1 - sh) * FactorPrices.output (Z s') α
              (StochasticProduction.next (Z s) α sh k) 1)) s ↔
      sh = α * β) ∧
    CRRAComputeHouseholds.savingShare 1 β (grossReturnC p q tech s) = β := by
  have hRc : ∀ s', 0 < grossReturnC p q tech s' := by
    intro s'
    have hδ := tech.hδ s'
    unfold grossReturnC HouseholdPortfolioComputeEquilibrium.computeReturn δcS
    have h1 : 0 < 1 - (tech.δw s' + tech.δr s' + tech.δo s') := by
      linarith [hδ.2.2.2]
    have h2 : 0 ≤ p / q := div_nonneg hp hq.le
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hterm : ∀ s', grossReturnC p q tech s' *
        (c / (β * grossReturnC p q tech s' * c)) = 1 / β := by
      intro s'
      field_simp [hβ.ne', hc.ne', (hRc s').ne']
    simp only [hterm]
    rw [StochasticEconomy.expect_const tech.hP]
    field_simp [hβ.ne']
  · intro g hg
    have hfun : (fun s' => grossReturnC p q tech s' * (c / (g * c)))
        = fun s' => (1 / g) * grossReturnC p q tech s' := by
      funext s'
      field_simp [hg.ne', hc.ne']
    rw [hfun, StochasticEconomy.expect_smul]
    have heq : β * ((1 / g) *
        StochasticEconomy.expect tech.P (grossReturnC p q tech) s)
        = (β * StochasticEconomy.expect tech.P (grossReturnC p q tech) s) / g := by
      ring
    rw [heq, div_eq_iff hg.ne']
    constructor <;> intro h <;> linarith
  · exact StochasticOwnerSaving.owner_euler (Pk := tech.P) (Z := Z) (δ := δ)
      (α := α) (β := β) (k := k) tech.hP hZ hδ1 hα hβ hβ1 hk s
  · exact StochasticProduction.euler_iff (P := tech.P) (Z := Z) (α := α)
      (β := β) (s := sh) (k := k) tech.hP hZ hα hβ hk hsh0 hsh1 s
  · simp [CRRAComputeHouseholds.savingShare]

/-- **Precautionary replacement (headline).** Facing the risky compute
return profile under the kernel row `tech.P s`, a CRRA household with
`σ > 1` saves at least the sure-return rate at equal mean, `σ < 1`
reverses it (Stage 1178 `precautionary_bridge`, cashing Stage 1111
`precautionary` / `risk_lowers_saving` with curvature renamed `σ`),
and the gap times funds `F` is a derived precautionary replacement
buffer. The sure profile is the constant expected compute return. -/
theorem precautionary_replacement (tech : TechShock S) (p q β σ F : ℝ)
    (s : S) (hF : 0 ≤ F)
    (H : CRRAValueIteration.Hyp σ β 1 (tech.P s) (grossReturnC p q tech))
    (Hs : CRRAValueIteration.Hyp σ β 1 (tech.P s)
      (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))) :
    (1 < σ → CRRAVerification.sstar σ β 1 (tech.P s)
        (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))
      ≤ CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech)) ∧
    (σ < 1 → CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech)
      ≤ CRRAVerification.sstar σ β 1 (tech.P s)
        (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))) ∧
    (1 < σ →
      CRRAVerification.sstar σ β 1 (tech.P s)
          (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech)) * F
        ≤ CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech) * F ∧
      0 ≤ (CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech) -
        CRRAVerification.sstar σ β 1 (tech.P s)
          (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))) * F) ∧
    (∀ s', CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech) s'
      = StochasticEconomy.expect tech.P (grossReturnC p q tech) s) := by
  have hbridge := CRRAComputeHouseholds.precautionary_bridge (J := S) (σ := σ)
    (β := β) (R := 1) (p := tech.P s) (ρ := grossReturnC p q tech) H Hs
  refine ⟨hbridge.1, hbridge.2.1, fun hσ => ?_, fun s' => rfl⟩
  have hle := hbridge.1 hσ
  exact ⟨mul_le_mul_of_nonneg_right hle hF,
    mul_nonneg (sub_nonneg.2 hle) hF⟩

/-- **Invariant band for compute capital (pathwise).** With outflow
rates in `[δlo, δhi] ⊂ (0, 1)` in every state and policy investment
bounded in `[Ilo, Ihi]`, `0 ≤ Ilo`, the band `[Ilo / δhi, Ihi / δlo]`
is invariant on every history; with `Ilo > 0` the stock never
vanishes, and it never explodes. -/
theorem band_invariant_compute (tech : TechShock S) (π : Policy S)
    (h : ℕ → S) (Kc0 Ilo Ihi δlo δhi : ℝ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ δcS tech s ∧ δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (_hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi)
    (hK0 : Ilo / δhi ≤ Kc0 ∧ Kc0 ≤ Ihi / δlo) :
    ∀ t, Ilo / δhi ≤ pathKc tech π h Kc0 t ∧
      pathKc tech π h Kc0 t ≤ Ihi / δlo ∧
      (0 < Ilo → 0 < pathKc tech π h Kc0 t) := by
  have hδhi0 : 0 < δhi := lt_of_lt_of_le hδlo hδle
  have hband_nn : 0 ≤ Ilo / δhi := div_nonneg hIlo hδhi0.le
  intro t
  induction t with
  | zero =>
    exact ⟨hK0.1, hK0.2, fun hIlo' => lt_of_lt_of_le (div_pos hIlo' hδhi0) hK0.1⟩
  | succ t ih =>
    have hKcnn : 0 ≤ pathKc tech π h Kc0 t := le_trans hband_nn ih.1
    have hstep : pathKc tech π h Kc0 (t + 1)
        = (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
          + π (h t) (pathKc tech π h Kc0 t) := by
      rw [pathKc]
      rfl
    have hδt := hδ (h t)
    have hIt := hI (h t) (pathKc tech π h Kc0 t)
    have hkey_lo : (1 - δhi) * (Ilo / δhi) + Ilo = Ilo / δhi := by
      field_simp
      ring
    have hkey_hi : (1 - δlo) * (Ihi / δlo) + Ihi = Ihi / δlo := by
      field_simp
      ring
    have h1 : (1 - δhi) * pathKc tech π h Kc0 t
        ≤ (1 - δcS tech (h t)) * pathKc tech π h Kc0 t :=
      mul_le_mul_of_nonneg_right (by linarith [hδt.2]) hKcnn
    have h2 : (1 - δhi) * (Ilo / δhi) ≤ (1 - δhi) * pathKc tech π h Kc0 t :=
      mul_le_mul_of_nonneg_left ih.1 (by linarith)
    have h3 : (1 - δcS tech (h t)) * pathKc tech π h Kc0 t
        ≤ (1 - δlo) * pathKc tech π h Kc0 t :=
      mul_le_mul_of_nonneg_right (by linarith [hδt.1]) hKcnn
    have h4 : (1 - δlo) * pathKc tech π h Kc0 t
        ≤ (1 - δlo) * (Ihi / δlo) :=
      mul_le_mul_of_nonneg_left ih.2.1 (by linarith)
    refine ⟨?_, ?_, fun hIlo' => ?_⟩
    · rw [hstep]
      linarith [h1, h2, hIt.1, hkey_lo.le]
    · rw [hstep]
      linarith [h3, h4, hIt.2, hkey_hi.le]
    · exact lt_of_lt_of_le (div_pos hIlo' hδhi0) (by
        rw [hstep]
        linarith [h1, h2, hIt.1, hkey_lo.le])

/-- **Replacement trichotomy under the policy (pathwise).** Stage 1150
`trichotomy` at the realised state: the stock is held, shrinks or
grows exactly as policy investment equals, falls short of, or exceeds
`requiredS`. A mean-depreciation rule investing `δbar * Kc` runs a
shortfall of exactly `(δcS tech s - δbar) * Kc`, positive exactly in
above-mean states. -/
theorem replacement_policy_trichotomy (tech : TechShock S) (π : Policy S)
    (h : ℕ → S) (Kc0 : ℝ) (n : ℕ) :
    (pathKc tech π h Kc0 (n + 1) = pathKc tech π h Kc0 n ↔
      π (h n) (pathKc tech π h Kc0 n)
        = requiredS tech (pathKc tech π h Kc0 n) (h n)) ∧
    (pathKc tech π h Kc0 (n + 1) < pathKc tech π h Kc0 n ↔
      0 < requiredS tech (pathKc tech π h Kc0 n) (h n)
        - π (h n) (pathKc tech π h Kc0 n)) ∧
    (pathKc tech π h Kc0 n < pathKc tech π h Kc0 (n + 1) ↔
      requiredS tech (pathKc tech π h Kc0 n) (h n)
        - π (h n) (pathKc tech π h Kc0 n) < 0) ∧
    (∀ δbar : ℝ, requiredS tech (pathKc tech π h Kc0 n) (h n)
        - δbar * pathKc tech π h Kc0 n
      = (δcS tech (h n) - δbar) * pathKc tech π h Kc0 n) ∧
    (∀ δbar : ℝ, 0 < pathKc tech π h Kc0 n → δbar < δcS tech (h n) →
      0 < requiredS tech (pathKc tech π h Kc0 n) (h n)
        - δbar * pathKc tech π h Kc0 n) := by
  have hKc : ∀ t, pathKc tech π h Kc0 (t + 1)
      = (1 - (tech.δw (h t) + tech.δr (h t) + tech.δo (h t)))
          * pathKc tech π h Kc0 t
        + (fun k => π (h k) (pathKc tech π h Kc0 k)) t := by
    intro t
    rw [pathKc]
    unfold stepKc δcS
    dsimp only
  have htri := ComputeReplacementPolicy.trichotomy
    (Kc := pathKc tech π h Kc0)
    (I := fun k => π (h k) (pathKc tech π h Kc0 k))
    (δw := fun k => tech.δw (h k)) (δr := fun k => tech.δr (h k))
    (δo := fun k => tech.δo (h k)) hKc n
  have hreq : ComputeReplacementPolicy.required (pathKc tech π h Kc0)
        (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
        (fun k => tech.δo (h k)) n
      = requiredS tech (pathKc tech π h Kc0 n) (h n) := by
    unfold ComputeReplacementPolicy.required requiredS δcS
    dsimp only
  have hshort : ComputeReplacementPolicy.shortfall (pathKc tech π h Kc0)
        (fun k => π (h k) (pathKc tech π h Kc0 k))
        (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
        (fun k => tech.δo (h k)) n
      = requiredS tech (pathKc tech π h Kc0 n) (h n)
        - π (h n) (pathKc tech π h Kc0 n) := by
    unfold ComputeReplacementPolicy.shortfall
    rw [hreq]
  rw [hreq] at htri
  rw [hshort] at htri
  refine ⟨htri.1, htri.2.1, htri.2.2, fun δbar => ?_, fun δbar hKc0 hlt => ?_⟩
  · unfold requiredS
    ring
  · unfold requiredS
    have : (δcS tech (h n) - δbar) * pathKc tech π h Kc0 n > 0 :=
      mul_pos (by linarith) hKc0
    linarith [this]

/-- **Portfolio allocation under return risk (in expectation).**
Interior allocation equalises expected marginal-utility-weighted
returns, not returns statewise; statewise dominance of compute over
goods carries to the weighted returns; a state-independent compute
return collapses the condition to Stage 1182 return equalisation,
with interior optimality exactly there (`portfolio_optimal`). -/
theorem portfolio_under_risk (tech : TechShock S) (p q Rg F : ℝ) (s : S)
    (w : S → ℝ) (hw : ∀ s', 0 < w s') :
    (StochasticEconomy.expect tech.P (fun s' => w s' * Rg) s
        = StochasticEconomy.expect tech.P
            (fun s' => w s' * grossReturnC p q tech s') s ↔
      StochasticEconomy.expect tech.P
          (fun s' => w s' * (Rg - grossReturnC p q tech s')) s = 0) ∧
    ((∀ s', Rg ≤ grossReturnC p q tech s') →
      StochasticEconomy.expect tech.P (fun s' => w s' * Rg) s
        ≤ StochasticEconomy.expect tech.P
            (fun s' => w s' * grossReturnC p q tech s') s) ∧
    (∀ Rc0 : ℝ, (∀ s', grossReturnC p q tech s' = Rc0) →
      (StochasticEconomy.expect tech.P (fun s' => w s' * Rg) s
          = StochasticEconomy.expect tech.P
              (fun s' => w s' * grossReturnC p q tech s') s ↔
        Rg = Rc0)) ∧
    (∀ (A α γ δ K L C δc Rc0 : ℝ),
      Rg = PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C →
      Rc0 = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q →
      0 < F →
      ((∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc0 F y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc0 F x) ↔
        Rg = Rc0)) := by
  have hE : 0 < StochasticEconomy.expect tech.P w s := by
    have hex : ∃ s', 0 < tech.P s s' := by
      by_contra hc
      push Not at hc
      have hsum : ∑ s', tech.P s s' = 0 :=
        Finset.sum_eq_zero fun s' _ => le_antisymm (hc s') (tech.hP.1 s s')
      rw [tech.hP.2 s] at hsum
      norm_num at hsum
    obtain ⟨s', hs'⟩ := hex
    unfold StochasticEconomy.expect
    exact Finset.sum_pos'
      (fun s'' _ => mul_nonneg (tech.hP.1 s s'') (hw s'').le)
      ⟨s', Finset.mem_univ s', mul_pos hs' (hw s')⟩
  have hRg : StochasticEconomy.expect tech.P (fun s' => w s' * Rg) s
      = Rg * StochasticEconomy.expect tech.P w s := by
    have hfun : (fun s' => w s' * Rg) = fun s' => Rg * w s' :=
      funext fun s' => mul_comm _ _
    rw [hfun, StochasticEconomy.expect_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : StochasticEconomy.expect tech.P
          (fun s' => w s' * (Rg - grossReturnC p q tech s')) s
        = StochasticEconomy.expect tech.P (fun s' => w s' * Rg) s
          - StochasticEconomy.expect tech.P
              (fun s' => w s' * grossReturnC p q tech s') s := by
      unfold StochasticEconomy.expect
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by ring
    constructor <;> intro h <;> linarith [hlin]
  · intro hdom
    exact StochasticEconomy.expect_mono tech.hP
      (f := fun s' => w s' * Rg)
      (g := fun s' => w s' * grossReturnC p q tech s')
      (fun s' => mul_le_mul_of_nonneg_left (hdom s') (hw s').le) s
  · intro Rc0 hRc0
    have hRc : StochasticEconomy.expect tech.P
          (fun s' => w s' * grossReturnC p q tech s') s
        = Rc0 * StochasticEconomy.expect tech.P w s := by
      have hfun : (fun s' => w s' * grossReturnC p q tech s')
          = fun s' => Rc0 * w s' :=
        funext fun s' => by rw [hRc0 s']; ring
      rw [hfun, StochasticEconomy.expect_smul]
    rw [hRg, hRc]
    constructor
    · intro h
      exact mul_right_cancel₀ hE.ne' h
    · intro h
      rw [h]
  · intro A α γ δ K L C δc Rc0 hRg' hRc0' hF
    rw [hRg', hRc0']
    exact HouseholdPortfolioComputeEquilibrium.portfolio_optimal
      A α γ δ K L C δc p q F hF

/-- **No statewise return equalisation (NEGATIVE).** When the return
ranking flips across two states, no single allocation is optimal in
both: Stage 1182 `corner_characterisation` forces the all-goods
corner in the state where goods dominate and the all-compute corner
where compute dominates. Equalisation survives only in expectation. -/
theorem no_statewise_return_equalisation (tech : TechShock S) (p q Rg F : ℝ)
    (s₁ s₂ : S) (hF : 0 < F)
    (h1 : grossReturnC p q tech s₁ < Rg)
    (h2 : Rg < grossReturnC p q tech s₂) :
    ¬ ∃ x, 0 ≤ x ∧ x ≤ F ∧
      (∀ y, 0 ≤ y → y ≤ F →
        HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (grossReturnC p q tech s₁) F y
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (grossReturnC p q tech s₁) F x) ∧
      (∀ y, 0 ≤ y → y ≤ F →
        HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (grossReturnC p q tech s₂) F y
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (grossReturnC p q tech s₂) F x) := by
  rintro ⟨x, hx0, hxF, hopt1, hopt2⟩
  have hcorner1 := (HouseholdPortfolioComputeEquilibrium.corner_characterisation
    Rg (grossReturnC p q tech s₁) F 0 0).2.1 h1 x hx0 hxF
  have hcorner2 := (HouseholdPortfolioComputeEquilibrium.corner_characterisation
    Rg (grossReturnC p q tech s₂) F 0 0).1 h2 x hx0 hxF
  have hx_eq_F : x = F :=
    hcorner1.2 (le_antisymm hcorner1.1 (hopt1 F hF.le le_rfl))
  have hx_eq_0 : x = 0 :=
    hcorner2.2 (le_antisymm hcorner2.1 (hopt2 0 le_rfl hF.le))
  linarith

/-- **Fixed mean-calibrated replacement is suboptimal (NEGATIVE).**
For `σ > 1` the sure-mean saving rate leaves a nonnegative
precautionary gap against the risky compute return, strict whenever
the risky rate strictly exceeds the sure rate, and the moment gap
underneath is Stage 1111 `moment_ge` (curvature renamed `σ`) at the
compute return. Stage 1111's inequality is weak, so strictness is
conditional, not claimed outright. -/
theorem fixed_replacement_suboptimal (tech : TechShock S) (p q β σ F : ℝ)
    (s : S) (hβ : 0 < β) (hF : 0 < F) (hp : 0 ≤ p) (hq : 0 < q) (hσ : 1 < σ)
    (H : CRRAValueIteration.Hyp σ β 1 (tech.P s) (grossReturnC p q tech))
    (Hs : CRRAValueIteration.Hyp σ β 1 (tech.P s)
      (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))) :
    0 ≤ CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech)
      - CRRAVerification.sstar σ β 1 (tech.P s)
          (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech)) ∧
    (CRRAVerification.sstar σ β 1 (tech.P s)
          (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))
        < CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech) →
      CRRAVerification.sstar σ β 1 (tech.P s)
            (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech)) * F
          < CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech) * F ∧
      0 < (CRRAVerification.sstar σ β 1 (tech.P s) (grossReturnC p q tech) -
        CRRAVerification.sstar σ β 1 (tech.P s)
          (CRRAPrecaution.sure (tech.P s) (grossReturnC p q tech))) * F) ∧
    β * (StochasticEconomy.expect tech.P (grossReturnC p q tech) s) ^ (1 - σ)
      ≤ β * ∑ s', tech.P s s' * (grossReturnC p q tech s') ^ (1 - σ) := by
  have hbridge := CRRAComputeHouseholds.precautionary_bridge (J := S) (σ := σ)
    (β := β) (R := 1) (p := tech.P s) (ρ := grossReturnC p q tech) H Hs
  have hle := hbridge.1 hσ
  have hRc : ∀ s', 0 < grossReturnC p q tech s' := by
    intro s'
    have hδ := tech.hδ s'
    unfold grossReturnC HouseholdPortfolioComputeEquilibrium.computeReturn δcS
    have h1 : 0 < 1 - (tech.δw s' + tech.δr s' + tech.δo s') := by
      linarith [hδ.2.2.2]
    have h2 : 0 ≤ p / q := div_nonneg hp hq.le
    linarith
  refine ⟨sub_nonneg.2 hle, fun hlt => ⟨?_, ?_⟩, ?_⟩
  · exact mul_lt_mul_of_pos_right hlt hF
  · exact mul_pos (sub_pos.2 hlt) hF
  · have hmoment := CRRAPrecaution.moment_ge (γ := σ) hσ
      (p := tech.P s) (ρ := grossReturnC p q tech)
      (fun s' => tech.hP.1 s s') (tech.hP.2 s) hRc
    have hexp : StochasticEconomy.expect tech.P (grossReturnC p q tech) s
        = ∑ s', tech.P s s' * grossReturnC p q tech s' := rfl
    rw [hexp]
    exact mul_le_mul_of_nonneg_left hmoment hβ.le

/-- **Degenerate-kernel regression.** A constant outflow rate recovers
the deterministic transition and Stage 1182 return, and `δcS` at a
fixed state is Stage 1147's `δc` at constant rate paths. -/
theorem degenerate_regression (tech : TechShock S) (π : Policy S)
    (Kc0 δc₀ p q : ℝ) (hδ : ∀ s, δcS tech s = δc₀) :
    (∀ s Kc, stepKc tech π s Kc = (1 - δc₀) * Kc + π s Kc) ∧
    (∀ s, grossReturnC p q tech s
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc₀ p q) ∧
    (∀ (h : ℕ → S) (n : ℕ), pathKc tech π h Kc0 (n + 1)
      = (1 - δc₀) * pathKc tech π h Kc0 n
        + π (h n) (pathKc tech π h Kc0 n)) ∧
    (∀ s, δcS tech s
      = ComputeCapitalTransition.δc (fun _ => tech.δw s) (fun _ => tech.δr s)
          (fun _ => tech.δo s) 0) := by
  refine ⟨fun s Kc => by unfold stepKc; rw [hδ s],
    fun s => by unfold grossReturnC; rw [hδ s],
    fun h n => by rw [pathKc]; unfold stepKc; rw [hδ (h n)],
    fun s => by simp [δcS, ComputeCapitalTransition.δc]⟩

#print axioms StochasticComputeCapitalPolicy.policy_admissible
#print axioms StochasticComputeCapitalPolicy.stochastic_euler_compute
#print axioms StochasticComputeCapitalPolicy.precautionary_replacement
#print axioms StochasticComputeCapitalPolicy.band_invariant_compute
#print axioms StochasticComputeCapitalPolicy.replacement_policy_trichotomy
#print axioms StochasticComputeCapitalPolicy.portfolio_under_risk
#print axioms StochasticComputeCapitalPolicy.no_statewise_return_equalisation
#print axioms StochasticComputeCapitalPolicy.fixed_replacement_suboptimal
#print axioms StochasticComputeCapitalPolicy.degenerate_regression

end StochasticComputeCapitalPolicy
