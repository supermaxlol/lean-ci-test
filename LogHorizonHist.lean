import LogHorizon

/-! Stage 671 (draft): long-horizon log saving when prices, payoffs and probabilities change over time
(670's open items: time-varying prices, Markov states, any exogenous dependence).

Everything in stage 670 may now depend on the history `h : List S` of past states: probabilities `π h`,
payoffs `R h`, prices `q h`, the best expected log return per unit spent `ℓ h`, attained by `z* h`. This covers
time-varying prices (history length is the date), Markov states (dependence on the last state) and any other
exogenous dependence. Prices are taken as given (not affected by the household's own plan).

(i)   `plan_bound`: every feasible plan over `n` periods from history `h` has value at most
      `a n · log W + b n h`, with the same `a n = 1 + β + … + βⁿ` as 670 and
      `b (n+1) h = β Σ_s π h s · b n (s :: h) + K (ℓ h) (β a n)`.
(ii)  `policy_value`: the plan "consume `W/(1 + β a n)`, hold the rest in `z* h`" is feasible and reaches the bound.

So the consumption rate `1/(1 + β a n)` does not depend on prices, payoffs or beliefs at all, and 670's limit
`1 − β` (`LogHorizon.rate_limit`) applies unchanged; only the portfolio `z* h` follows the current environment.
Not claimed: environments that react to the household's own plan; other utilities.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace LogHorizonHist
open LogHorizon (ret cost L K a a_succ a_zero one_le_a step_bound step_attained Plan)

variable {S J : Type*} [Fintype S] [Fintype J]

/-- Value of a plan over `n` periods, environment depending on history. -/
def val (π : List S → S → ℝ) (R : List S → S → J → ℝ) (β : ℝ) (P : Plan S J) :
    ℕ → List S → ℝ → ℝ
  | 0, _, W => Real.log W
  | n + 1, h, W =>
    Real.log (P n h W).1 + β * ∑ s, π h s * val π R β P n (s :: h) (ret (R h) (P n h W).2 s)

/-- The history-dependent constants. -/
def b (π : List S → S → ℝ) (β : ℝ) (ℓ : List S → ℝ) : ℕ → List S → ℝ
  | 0, _ => 0
  | n + 1, h => β * ∑ s, π h s * b π β ℓ n (s :: h) + K (ℓ h) (β * a β n)

/-- Feasible plans. -/
def Feasible (q : List S → J → ℝ) (R : List S → S → J → ℝ) (P : Plan S J) : Prop :=
  ∀ n h W, 0 < W → 0 < (P n h W).1 ∧ (∀ j, 0 ≤ (P n h W).2 j) ∧ 0 < cost (q h) (P n h W).2 ∧
    (∀ s, 0 < ret (R h) (P n h W).2 s) ∧ (P n h W).1 + cost (q h) (P n h W).2 ≤ W

lemma exp_affine {π : S → ℝ} {R : S → J → ℝ} (_hπ1 : ∑ s, π s = 1) (A : ℝ) (B : S → ℝ) (z : J → ℝ) :
    ∑ s, π s * (A * Real.log (ret R z s) + B s) = A * L π R z + ∑ s, π s * B s := by
  unfold L
  have : ∀ s, π s * (A * Real.log (ret R z s) + B s) = A * (π s * Real.log (ret R z s)) + π s * B s :=
    fun s => by ring
  rw [sum_congr rfl fun s _ => this s, sum_add_distrib, ← mul_sum]

variable {π : List S → S → ℝ} {R : List S → S → J → ℝ} {q : List S → J → ℝ} {ℓ : List S → ℝ}

/-- (i) Every feasible plan is bounded. -/
theorem plan_bound (hπ : ∀ h s, 0 ≤ π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hbound : ∀ h (z : J → ℝ), (∀ j, 0 ≤ z j) → 0 < cost (q h) z → (∀ s, 0 < ret (R h) z s) →
      L (π h) (R h) z ≤ ℓ h + Real.log (cost (q h) z))
    {β : ℝ} (hβ : 0 < β) {P : Plan S J} (hP : Feasible q R P) :
    ∀ n h W, 0 < W → val π R β P n h W ≤ a β n * Real.log W + b π β ℓ n h := by
  intro n
  induction n with
  | zero => intro h W _; simp [val, a_zero, b]
  | succ n ih =>
    intro h W hW
    obtain ⟨hc, hz, hcost, hret, hbud⟩ := hP n h W hW
    have hsum : ∑ s, π h s * val π R β P n (s :: h) (ret (R h) (P n h W).2 s) ≤
        ∑ s, π h s * (a β n * Real.log (ret (R h) (P n h W).2 s) + b π β ℓ n (s :: h)) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _ _ (hret s)) (hπ h s)
    rw [exp_affine (hπ1 h)] at hsum
    have hγ : 0 < β * a β n := mul_pos hβ (by linarith [one_le_a hβ.le n])
    have hstep := step_bound (hbound h) hγ hc hz hcost hret hbud
    show Real.log (P n h W).1 +
      β * ∑ s, π h s * val π R β P n (s :: h) (ret (R h) (P n h W).2 s) ≤ _
    rw [a_succ]
    simp only [b]
    nlinarith [mul_le_mul_of_nonneg_left hsum hβ.le]

/-- The policy, with the current environment's best portfolio. -/
def pol (β : ℝ) (zs : List S → J → ℝ) : Plan S J := fun n h W =>
  (W / (1 + β * a β n), (β * a β n * W / (1 + β * a β n)) • zs h)

/-- (ii) The policy is feasible and reaches the bound. -/
theorem policy_value (hπ1 : ∀ h, ∑ s, π h s = 1) {zs : List S → J → ℝ} (hzs : ∀ h j, 0 ≤ zs h j)
    (hq : ∀ h, cost (q h) (zs h) = 1) (hrs : ∀ h s, 0 < ret (R h) (zs h) s)
    (hLs : ∀ h, L (π h) (R h) (zs h) = ℓ h) {β : ℝ} (hβ : 0 < β) :
    Feasible q R (pol β zs) ∧
      ∀ n h W, 0 < W → val π R β (pol β zs) n h W = a β n * Real.log W + b π β ℓ n h := by
  have hγ : ∀ n, 0 < β * a β n := fun n => mul_pos hβ (by linarith [one_le_a hβ.le n])
  constructor
  · intro n h W hW
    obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
      step_attained (hπ1 h) (hzs h) (hq h) (hrs h) (hLs h) (hγ n) hW
    exact ⟨h1, h2, h3, h4, h5.le⟩
  · intro n
    induction n with
    | zero => intro h W _; simp [val, a_zero, b]
    | succ n ih =>
      intro h W hW
      obtain ⟨-, -, -, h4, -, h6⟩ :=
        step_attained (hπ1 h) (hzs h) (hq h) (hrs h) (hLs h) (hγ n) hW
      show Real.log (pol β zs n h W).1 +
        β * ∑ s, π h s * val π R β (pol β zs) n (s :: h) (ret (R h) (pol β zs n h W).2 s) = _
      rw [sum_congr rfl fun s _ => by rw [show (pol β zs n h W).2 = (β * a β n * W / (1 + β * a β n)) • zs h from rfl, ih _ _ (h4 s)], exp_affine (hπ1 h), a_succ]
      simp only [b, pol] at h6 ⊢
      linarith

end LogHorizonHist

end

#print axioms LogHorizonHist.plan_bound
#print axioms LogHorizonHist.policy_value
