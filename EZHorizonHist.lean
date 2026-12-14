import EZHorizon

/-! Stage 677 (draft): stage 676 with time-varying prices and history-dependent continuation values
(676's open item; 671 did this for log utility only).

(i)   `AseqT`, `AseqT_pos`, `dated_value`: prices, payoffs and the certainty equivalent may change with the date.
      With `m n` the best certainty equivalent per unit spent when `n` periods are left, the value coefficients
      follow `A (n+1) = nextA ρ β (m n) (A n)`, and 676's bound and plan hold at every date.
(ii)  `Mt`, `Mt_hom`: when next period's value depends on the state `s` (Markov or history-dependent environments),
      the continuation is the certainty equivalent `G` of the state wealths weighted by `a s > 0`, the
      wealth-equivalent value coefficient of state `s` (`a s = A(s::h)^(1/ρ)` in Epstein–Zin units). For any `G`
      homogeneous of degree one on nonnegative state vectors and nonnegative payoffs, `Mt z = G(a · R z)` is
      homogeneous of degree one in the portfolio.
(iii) `hist_step`, `hist_attained`: so at every history the step is 676's (669's) problem with `M = Mt` and `m` its
      best value per unit spent: the bound and the explicit plan hold, the consumption rate is
      `1 / (1 + kap (β A) ρ m)`, independent of wealth.

So 676's conclusions (portfolio separation, wealth-independent consumption rate) hold with time-varying prices and
dependent states, for any elasticity and any homogeneous risk attitude. Unlike the log case (671), the consumption
rate now depends on the environment, through `m` and the continuation coefficients.
Not claimed: existence of the best portfolio `z*` for `Mt` (from 660/668 when `G` is continuous); a separate
history-by-history plan theorem (the step is applied history by history, as in 671); environments that react to the
household's own plan.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace EZHorizonHist
open EISPlan EISBox EZHorizon

variable {J S : Type*} [Fintype J] [Fintype S]

/-- (i) Value coefficients with date-dependent best values `m n`. -/
def AseqT (ρ β : ℝ) (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextA ρ β (m n) (AseqT ρ β m n)

lemma AseqT_pos {ρ β : ℝ} {m : ℕ → ℝ} (hβ : 0 < β) (hm : ∀ n, 0 < m n) (n : ℕ) :
    0 < AseqT ρ β m n := by
  induction n with
  | zero => show (0 : ℝ) < 1; norm_num
  | succ n ih =>
    show 0 < nextA ρ β (m n) (AseqT ρ β m n)
    exact Real.rpow_pos_of_pos (by linarith [kap_pos (ρ := ρ) (mul_pos hβ ih) (hm n)]) _

/-- (i) The step at every date. -/
theorem dated_value {ρ β y : ℝ} {m : ℕ → ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hm : ∀ n, 0 < m n) (hy : 0 < y) {M : ℕ → (J → ℝ) → ℝ} {q : ℕ → J → ℝ}
    (hhom : ∀ n (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M n (t • z) = t * M n z)
    (hbound : ∀ n (z : J → ℝ), (∀ j, 0 ≤ z j) → M n z ≤ m n * ∑ j, q n j * z j)
    {zs : ℕ → J → ℝ} (hzs : ∀ n j, 0 ≤ zs n j) (hq : ∀ n, ∑ j, q n j * zs n j = 1)
    (hMs : ∀ n, M n (zs n) = m n) (n : ℕ) :
    (∀ (c : ℝ) (z : J → ℝ), 0 < c → (∀ j, 0 ≤ z j) → c + ∑ j, q n j * z j ≤ y → 0 < M n z →
        U ρ c + β * AseqT ρ β m n * U ρ (M n z) ≤ AseqT ρ β m (n + 1) * U ρ y) ∧
      U ρ (c0 ρ β (m n) (AseqT ρ β m n) y) +
          β * AseqT ρ β m n * U ρ (M n ((y - c0 ρ β (m n) (AseqT ρ β m n) y) • zs n)) =
        AseqT ρ β m (n + 1) * U ρ y :=
  ⟨fun _ _ hc hz hbud hMz =>
      bellman_step hρ1 hρ0 hβ (AseqT_pos hβ hm n) (hm n) hy (hbound n) hc hz hbud hMz,
    (bellman_attained hρ1 hβ (AseqT_pos hβ hm n) (hm n) hy (hhom n) (hzs n) (hq n) (hMs n)).2⟩

/-- State payoffs. -/
def pay (R : S → J → ℝ) (z : J → ℝ) : S → ℝ := fun s => ∑ j, R s j * z j

/-- (ii) The continuation certainty equivalent with state-dependent value coefficients. -/
def Mt (G : (S → ℝ) → ℝ) (a : S → ℝ) (R : S → J → ℝ) (z : J → ℝ) : ℝ :=
  G (fun s => a s * pay R z s)

omit [Fintype S] in
/-- (ii) It is homogeneous of degree one in the portfolio. -/
theorem Mt_hom {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ}
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (ha : ∀ s, 0 ≤ a s) (hR : ∀ s j, 0 ≤ R s j) :
    ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → Mt G a R (t • z) = t * Mt G a R z := by
  intro z t hz ht
  have hv : ∀ s, 0 ≤ a s * pay R z s := fun s =>
    mul_nonneg (ha s) (sum_nonneg fun j _ => mul_nonneg (hR s j) (hz j))
  unfold Mt
  rw [← hG _ t hv ht]
  congr 1
  funext s
  show a s * ∑ j, R s j * (t * z j) = t * (a s * ∑ j, R s j * z j)
  rw [show ∑ j, R s j * (t * z j) = t * ∑ j, R s j * z j by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
  ring

omit [Fintype S] in
/-- (iii) The Bellman bound at any history. -/
theorem hist_step {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hA : 0 < A)
    (hm : 0 < m) (hy : 0 < y) {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → Mt G a R z ≤ m * ∑ j, q j * z j)
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y)
    (hMz : 0 < Mt G a R z) :
    U ρ c + β * A * U ρ (Mt G a R z) ≤ nextA ρ β m A * U ρ y :=
  bellman_step hρ1 hρ0 hβ hA hm hy hbound hc hz hbud hMz

omit [Fintype S] in
/-- (iii) The explicit plan reaches it. -/
theorem hist_attained {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hA : 0 < A) (hm : 0 < m)
    (hy : 0 < y) {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (ha : ∀ s, 0 ≤ a s) (hR : ∀ s j, 0 ≤ R s j)
    {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1) (hMs : Mt G a R zs = m) :
    c0 ρ β m A y + ∑ j, q j * ((y - c0 ρ β m A y) • zs) j = y ∧
      U ρ (c0 ρ β m A y) + β * A * U ρ (Mt G a R ((y - c0 ρ β m A y) • zs)) =
        nextA ρ β m A * U ρ y :=
  bellman_attained hρ1 hβ hA hm hy (Mt_hom hG ha hR) hzs hq hMs

end EZHorizonHist

end

#print axioms EZHorizonHist.dated_value
#print axioms EZHorizonHist.Mt_hom
#print axioms EZHorizonHist.hist_attained
