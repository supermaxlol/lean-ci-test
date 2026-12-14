import DerivedReliability
import ClaimsIncentive

/-! Stage 821 : one evidence test sets verification, the penalty, accepted claims and reliability.

804 takes the error rates `α`, `β` of the production test as given; 805 takes the verification probability `v` and the
penalty `k` as given; 806 takes the expected claims `E` as given. Here one test of strictness `σ ∈ [0, 1]` is used for
everything. The evidence technology (a primitive) is the linear family `α(σ) = a (1 − σ)` (false accept) and
`β(σ) = b σ` (false reject), `a, b ∈ (0, 1]`: a stricter test lets fewer false reports through and rejects more true
ones. The same test checks production reports (804) and members' claims (805).

(i)   `rates`: `α` falls and `β` rises with `σ`; both lie in `[0, 1]`.
(ii)  `ic_of_strict`, `least_penalty_eq`: a false claim passes with probability `α(σ)`, so verification is
      `v = 1 − α(σ)`. With the member's stake `k` as the penalty, false claims do not pay at every
      `σ ≥ σ₀ = max 0 (1 − k / (a (B + k)))` (`B` the claim benefit). The least penalty at `σ` is
      `α(σ) B / (1 − α(σ))`.
(iii) `accepted_claims`: an honest claim passes with probability `1 − β(σ)`, so the expected accepted honest claims
      are `E(σ) = (1 − b σ) m`, `m` the mean loss (818 (iii)). `E` falls with `σ`.
(iv)  `best_test`: the 804 floor numerator `π (1 − β(σ)) d − α(σ) (1 − π) w` is linear in `σ`, with slope
      `s = a (1 − π) w − π b d`. Over the tests that stop false claims, `[σ₀, 1]`, it is maximised at `σ* = 1` if
      `s ≥ 0` and at `σ* = σ₀` otherwise.
(v)   `evidence_equilibrium`: at `σ*`, false claims do not pay, the 804 floor numerator is the largest among the
      tests that stop false claims, verification is `1 − α(σ*)`, and `E(σ*) = (1 − b σ*) m`. One `σ` sets them all.

Not claimed: a linear test family (any other family needs its own optimum); the objective in (iv) is the 804 floor
alone (Part 5 states the welfare objective); members risk-neutral in the claim decision (805). -/
noncomputable section

namespace EvidenceMechanism
open ClaimsIncentive DerivedReliability

/-- False-accept rate of the test of strictness `σ`. -/
def al (a σ : ℝ) : ℝ := a * (1 - σ)

/-- False-reject rate. -/
def be (b σ : ℝ) : ℝ := b * σ

/-- (i) The two error rates. -/
theorem rates {a b σ σ' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hσ : σ ≤ σ') : al a σ' ≤ al a σ ∧ be b σ ≤ be b σ' ∧ 0 ≤ al a σ ∧ al a σ ≤ 1 ∧ 0 ≤ be b σ ∧ be b σ ≤ 1 := by
  unfold al be
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The least strictness that stops false claims with stake `k`. -/
def s0 (a B k : ℝ) : ℝ := max 0 (1 - k / (a * (B + k)))

theorem s0_le_one {a B k : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k) : s0 a B k ≤ 1 := by
  unfold s0
  have : 0 ≤ k / (a * (B + k)) := by positivity
  exact max_le zero_le_one (by linarith)

/-- (ii) False claims do not pay at every test at least as strict as `σ₀`. -/
theorem ic_of_strict {a B k σ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k) (hσ : s0 a B k ≤ σ) :
    gain (1 - al a σ) B k ≤ 0 := by
  have hσ' : 1 - k / (a * (B + k)) ≤ σ := (le_max_right _ _).trans hσ
  have hBk : 0 < B + k := by linarith
  have h1 : 1 - σ ≤ k / (a * (B + k)) := by linarith
  have h2 : a * (1 - σ) * (B + k) ≤ k := by
    have := mul_le_mul_of_nonneg_left h1 (mul_pos ha hBk).le
    rw [mul_div_cancel₀ _ (mul_pos ha hBk).ne'] at this
    nlinarith
  unfold gain al
  nlinarith

/-- (ii) The least penalty at a given test. -/
theorem least_penalty_eq {a B σ k : ℝ} (hα : al a σ < 1) :
    gain (1 - al a σ) B k ≤ 0 ↔ al a σ * B / (1 - al a σ) ≤ k := by
  have hv : 0 < 1 - al a σ := by linarith
  rw [least_penalty hv, sub_sub_cancel]

/-- Expected accepted honest claims. -/
def Eacc (b σ m : ℝ) : ℝ := (1 - be b σ) * m

/-- (iii) Accepted claims fall with strictness. -/
theorem accepted_claims {b σ σ' m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (hσ : σ ≤ σ') :
    Eacc b σ' m ≤ Eacc b σ m ∧ Eacc b σ m = m - b * σ * m := by
  unfold Eacc be
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hσ hb], by ring⟩

/-- The floor numerator at strictness `σ`. -/
def fl (π d w a b σ : ℝ) : ℝ := num π d w (al a σ) (be b σ)

theorem fl_linear (π d w a b σ : ℝ) :
    fl π d w a b σ = (π * d - a * (1 - π) * w) + (a * (1 - π) * w - π * b * d) * σ := by
  unfold fl num al be; ring

/-- The best test among those that stop false claims. -/
def sstar (π d w a b lo : ℝ) : ℝ := if 0 ≤ a * (1 - π) * w - π * b * d then 1 else lo

/-- (iv) The best test maximises the floor numerator on `[lo, 1]`. -/
theorem best_test {π d w a b lo σ : ℝ} (hlo : lo ≤ σ) (h1 : σ ≤ 1) :
    lo ≤ sstar π d w a b lo ∧ sstar π d w a b lo ≤ 1 ∧ fl π d w a b σ ≤ fl π d w a b (sstar π d w a b lo) := by
  unfold sstar
  split_ifs with hs
  · refine ⟨hlo.trans h1, le_rfl, ?_⟩
    rw [fl_linear, fl_linear]; nlinarith
  · push Not at hs
    refine ⟨le_rfl, hlo.trans h1, ?_⟩
    rw [fl_linear, fl_linear]; nlinarith

/-- (v) One test sets verification, the penalty condition, accepted claims and the reliability floor. -/
theorem evidence_equilibrium {π d w a b B k m : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k) :
    let σs := sstar π d w a b (s0 a B k)
    s0 a B k ≤ σs ∧ σs ≤ 1 ∧ gain (1 - al a σs) B k ≤ 0 ∧
    (∀ σ, s0 a B k ≤ σ → σ ≤ 1 → fl π d w a b σ ≤ fl π d w a b σs) ∧
    Eacc b σs m = (1 - b * σs) * m := by
  intro σs
  have hb := best_test (π := π) (d := d) (w := w) (a := a) (b := b) (le_refl (s0 a B k)) (s0_le_one ha hB hk)
  exact ⟨hb.1, hb.2.1, ic_of_strict ha hB hk hb.1,
    fun σ h0 h1 => (best_test (π := π) (d := d) (w := w) (a := a) (b := b) h0 h1).2.2, rfl⟩

#print axioms EvidenceMechanism.rates
#print axioms EvidenceMechanism.s0_le_one
#print axioms EvidenceMechanism.ic_of_strict
#print axioms EvidenceMechanism.least_penalty_eq
#print axioms EvidenceMechanism.accepted_claims
#print axioms EvidenceMechanism.fl_linear
#print axioms EvidenceMechanism.best_test
#print axioms EvidenceMechanism.evidence_equilibrium

end EvidenceMechanism
