import ExpectedFloor

/-! Stage 804 (draft): the productive probability derived from production and evidence.

798 assumes that each date is productive AND certified with probability at least `p`. Here `p` comes from two
primitives: the production process (date `t` is productive, event `Prod_t`, with probability at least `π`) and the
evidence test (certification event `Acc_t`), which passes a productive date with probability at least `1 − β`
(false-reject rate `β`) and passes an unproductive date with probability at most `α` (false-accept rate). A false
accept is costly: the fund pays `w ≥ 0` on it (a claim or fee paid against output that did not happen).

(i)   `exp_floor_net`: 798's expected floor with a cost on a second event: if every date keeps the share
      `c ∈ [0, 1)`, adds `d` on `G_t` (probability at least `p`) and loses at most `w` on `F_t` (probability at most
      `q`), then `E[B_t] ≥ min(E[B₀], (p d − q w) / (1 − c))`.
(ii)  `derived_rates`: the productive-and-certified event has probability at least `π (1 − β)`, the false-accept
      event at most `α (1 − π)`.
(iii) `derived_floor`: hence `E[B_t] ≥ min(E[B₀], (π (1 − β) d − α (1 − π) w) / (1 − c))`, with every rate a
      primitive of production or of the evidence test.
(iv)  `tradeoff`: the floor's numerator falls with both error rates. A stricter test that lowers `α` by `a` and
      raises `β` by `b` raises it exactly when `(1 − π) w a > π d b`.

Sharp: the rates are bounds per date, not a model of how the test is built; nothing here uses independence across
dates (expectation is linear). Not claimed: a path-by-path floor (false under joint failure, 796), or the optimal
test. -/
noncomputable section
open MeasureTheory

namespace DerivedReliability

/-- (i) The expected floor with a gain event and a loss event. -/
theorem exp_floor_net {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {G F : ℕ → Set Ω} {c d w p q : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hint : ∀ t, Integrable (B t) μ) (hG : ∀ t, MeasurableSet (G t))
    (hF : ∀ t, MeasurableSet (F t))
    (hstep : ∀ t ω, c * B t ω + (G t).indicator (fun _ => d) ω - (F t).indicator (fun _ => w) ω ≤ B (t + 1) ω)
    (hp : ∀ t, p ≤ μ.real (G t)) (hq : ∀ t, μ.real (F t) ≤ q) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c)) ≤ ∫ ω, B t ω ∂μ := by
  have hrec : ∀ n, c * ∫ ω, B n ω ∂μ + (p * d - q * w) ≤ ∫ ω, B (n + 1) ω ∂μ := by
    intro n
    have hi1 : Integrable (fun ω => c * B n ω) μ := (hint n).const_mul c
    have hi2 : Integrable (fun ω => (G n).indicator (fun _ => d) ω) μ := (integrable_const d).indicator (hG n)
    have hi3 : Integrable (fun ω => (F n).indicator (fun _ => w) ω) μ := (integrable_const w).indicator (hF n)
    have hi12 : Integrable (fun ω => c * B n ω + (G n).indicator (fun _ => d) ω) μ := hi1.add hi2
    have hm : ∫ ω, (c * B n ω + (G n).indicator (fun _ => d) ω - (F n).indicator (fun _ => w) ω) ∂μ
        ≤ ∫ ω, B (n + 1) ω ∂μ :=
      integral_mono (hi12.sub hi3) (hint (n + 1)) (fun ω => hstep n ω)
    rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_indicator_const d (hG n), integral_indicator_const w (hF n), smul_eq_mul, smul_eq_mul] at hm
    have h1 := mul_le_mul_of_nonneg_right (hp n) hd
    have h2 := mul_le_mul_of_nonneg_right (hq n) hw
    linarith
  set L := min (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c))
  have hL : (1 - c) * L ≤ p * d - q * w := by
    have := min_le_right (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * ((p * d - q * w) / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = p * d - q * w := by field_simp
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      have h1 := hrec n
      have h2 := mul_le_mul_of_nonneg_left ih hc0
      linarith

/-- (ii) The rates in terms of production and evidence. -/
theorem derived_rates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Pr A : Set Ω} {π α β : ℝ} (hPr : MeasurableSet Pr) (hβ1 : β ≤ 1) (hα : 0 ≤ α)
    (hπ : π ≤ μ.real Pr) (hpass : (1 - β) * μ.real Pr ≤ μ.real (Pr ∩ A))
    (hfalse : μ.real (Prᶜ ∩ A) ≤ α * μ.real Prᶜ) :
    π * (1 - β) ≤ μ.real (Pr ∩ A) ∧ μ.real (Prᶜ ∩ A) ≤ α * (1 - π) := by
  have hc : μ.real Prᶜ = 1 - μ.real Pr := by rw [measureReal_compl hPr, probReal_univ]
  constructor
  · have := mul_le_mul_of_nonneg_right hπ (by linarith : 0 ≤ 1 - β)
    linarith
  · rw [hc] at hfalse
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - μ.real Pr ≤ 1 - π) hα
    linarith

/-- (iii) The expected floor in terms of primitives. -/
theorem derived_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {Pr A : ℕ → Set Ω} {c d w π α β : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hβ1 : β ≤ 1) (hα : 0 ≤ α) (hint : ∀ t, Integrable (B t) μ)
    (hPr : ∀ t, MeasurableSet (Pr t)) (hA : ∀ t, MeasurableSet (A t))
    (hstep : ∀ t ω, c * B t ω + (Pr t ∩ A t).indicator (fun _ => d) ω
      - ((Pr t)ᶜ ∩ A t).indicator (fun _ => w) ω ≤ B (t + 1) ω)
    (hπ : ∀ t, π ≤ μ.real (Pr t)) (hpass : ∀ t, (1 - β) * μ.real (Pr t) ≤ μ.real (Pr t ∩ A t))
    (hfalse : ∀ t, μ.real ((Pr t)ᶜ ∩ A t) ≤ α * μ.real (Pr t)ᶜ) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) ((π * (1 - β) * d - α * (1 - π) * w) / (1 - c)) ≤ ∫ ω, B t ω ∂μ :=
  exp_floor_net μ hc0 hc1 hd hw hint (fun t => (hPr t).inter (hA t)) (fun t => (hPr t).compl.inter (hA t))
    hstep (fun t => (derived_rates μ (hPr t) hβ1 hα (hπ t) (hpass t) (hfalse t)).1)
    (fun t => (derived_rates μ (hPr t) hβ1 hα (hπ t) (hpass t) (hfalse t)).2) t

/-- The floor's numerator. -/
def num (π d w α β : ℝ) : ℝ := π * (1 - β) * d - α * (1 - π) * w

/-- (iv) The evidence trade-off. -/
theorem tradeoff (π d w α β a b : ℝ) :
    num π d w α β < num π d w (α - a) (β + b) ↔ π * d * b < (1 - π) * w * a := by
  unfold num
  constructor <;> intro h <;> nlinarith [h]

#print axioms DerivedReliability.exp_floor_net
#print axioms DerivedReliability.derived_rates
#print axioms DerivedReliability.derived_floor
#print axioms DerivedReliability.tradeoff

end DerivedReliability
