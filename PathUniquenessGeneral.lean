import Laguerre
import PathUniquenessTwoClass

/-!
# Stage 397 (draft): path uniqueness for every patience profile, every γ > 1, every horizon

Setting: the stage-364 system with no issuance (`g = 0`), `IsFix N π c κ ρ` with
`c h k = b h ^ k`, any finite set of households with patience `b h > 0` (no restriction on
the number of distinct values) and weights `π h ≥ 0`.

Result: any two fixed points coincide, for every `0 < κ < 1` (every `γ > 1`) and every `N`.
This extends Stage 396 (two patience values) to arbitrary profiles.

Method (sign alternation, no determinants). Stage 396 gives the backward secant recursion
`E_t - w_t X_t = E_{t+1} + ρ'_t u_t` with `sign(E_t - w_t X_t) = sign X_t` (`key`), and the
forcing `u_t = Σ_j β_j B_j^t` over distinct patience values `B_j`, where
`β_j = -Q_j D(B_j)`, `Q_j ≥ 0`, `D(b) = Σ_k b^k X_k`.
* (T) `transfer`: each sign alternation of `X` forces one of `u`, with the same final sign.
* (L) `Laguerre.laguerre`: an exponential sum alternates no more often than its coefficients
  do. It applies to `u` (exponents `log B_j`) and to `D ∘ exp` (exponents `k`).
* (∞) `Laguerre.eventually_sign`: for large arguments an exponential sum has the sign of its
  last nonzero coefficient.
Take `r` maximal with `d = Q·D(B)` alternating `r` times. Chaining (L), (T), (∞) produces
`r + 1` alternations of `β = -d`, a contradiction, unless `X = 0` (`core_general`).
-/

open Finset PathUniquenessNoIssuance PathUniquenessTwoClass Laguerre

namespace PathUniquenessGeneral

/-! ## Sign arithmetic -/

theorem sgn1 {a b c : ℝ} (h1 : a * c < 0) (h2 : 0 < b * c) : a * b < 0 := by
  by_contra hh
  push Not at hh
  have e : a * b * (c * c) = (a * c) * (b * c) := by ring
  have := mul_nonneg hh (mul_self_nonneg c)
  linarith [mul_neg_of_neg_of_pos h1 h2]

theorem sgn2 {a b c : ℝ} (h1 : 0 < a * c) (h2 : 0 < b * c) : 0 < a * b := by
  by_contra hh
  push Not at hh
  have e : a * b * (c * c) = (a * c) * (b * c) := by ring
  have := mul_nonpos_of_nonpos_of_nonneg hh (mul_self_nonneg c)
  linarith [mul_pos h1 h2]

theorem sgn3 {a b c : ℝ} (h1 : a * b < 0) (h2 : 0 < b * c) : a * c < 0 := by
  by_contra hh
  push Not at hh
  have e : a * c * (b * b) = (a * b) * (b * c) := by ring
  have := mul_nonneg hh (mul_self_nonneg b)
  linarith [mul_neg_of_neg_of_pos h1 h2]

theorem sgn4 {x y a b : ℝ} (hxy : x * y < 0) (ha : 0 < a * x) (hb : 0 < b * y) : a * b < 0 := by
  by_contra hh
  push Not at hh
  have e : a * b * (x * y) = (a * x) * (b * y) := by ring
  have := mul_nonpos_of_nonneg_of_nonpos hh hxy.le
  linarith [mul_pos ha hb]

theorem sgnQ {q1 q2 x y : ℝ} (h1 : 0 ≤ q1) (h2 : 0 ≤ q2) (h : q1 * x * (q2 * y) < 0) :
    x * y < 0 := by
  by_contra hh
  push Not at hh
  have e : q1 * x * (q2 * y) = (q1 * q2) * (x * y) := by ring
  have := mul_nonneg (mul_nonneg h1 h2) hh
  linarith

/-! ## Alternation combinatorics -/

theorem mono_le {k : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, k i < k (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → k i ≤ k j := by
  intro i j hij hj
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with e | lt
    · rw [e]
    · have a := h j (by omega)
      have b := ih (by omega) (by omega)
      omega

theorem alt_lt {c : ℕ → ℝ} {m n : ℕ} (h : AltS c m n) : n < m := by
  obtain ⟨k, hk, hkm, _⟩ := h
  have : ∀ i ≤ n, i ≤ k i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have a := hk i (by omega)
      have b := ih (by omega)
      omega
  have := this n le_rfl
  omega

theorem ne_of_alt {c : ℕ → ℝ} {k : ℕ → ℕ} {n : ℕ}
    (halt : ∀ i < n, c (k i) * c (k (i + 1)) < 0) (hlast : c (k n) ≠ 0) :
    ∀ i ≤ n, c (k i) ≠ 0 := by
  intro i hi e
  rcases Nat.lt_or_eq_of_le hi with hlt | heq
  · have := halt i hlt
    rw [e, zero_mul] at this
    exact lt_irrefl _ this
  · rw [heq] at e
    exact hlast e

theorem last_nonzero {c : ℕ → ℝ} {M j0 : ℕ} (hj0 : j0 < M) (h : c j0 ≠ 0) :
    ∃ js, js < M ∧ c js ≠ 0 ∧ ∀ j, js < j → j < M → c j = 0 := by
  classical
  refine ⟨Nat.findGreatest (fun j => c j ≠ 0) (M - 1), ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  · exact Nat.findGreatest_spec (P := fun j => c j ≠ 0) (show j0 ≤ M - 1 by omega) h
  · intro j h1 h2
    have := Nat.findGreatest_is_greatest (P := fun j => c j ≠ 0) h1 (by omega)
    push Not at this
    exact this

theorem altS_of_neg {c c' : ℕ → ℝ} {m n : ℕ} (hc : ∀ j, c' j = -c j) (h : AltS c' m n) :
    AltS c m n := by
  obtain ⟨k, hk, hkm, halt⟩ := h
  refine ⟨k, hk, hkm, fun i hi => ?_⟩
  have := halt i hi
  rw [hc, hc, neg_mul_neg] at this
  exact this

/-- **End adjustment.** An alternation witness either extends by one, or can be made to end at
the last nonzero entry. -/
theorem end_adjust {c : ℕ → ℝ} {m n js : ℕ} (hjs : js < m) (hc : c js ≠ 0)
    (hz : ∀ j, js < j → j < m → c j = 0) (h : AltS c m n) :
    AltS c m (n + 1) ∨ ∃ k : ℕ → ℕ, (∀ i < n, k i < k (i + 1)) ∧ k n = js ∧
      ∀ i < n, c (k i) * c (k (i + 1)) < 0 := by
  obtain ⟨k, hk, hkm, halt⟩ := h
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · right
    exact ⟨fun _ => js, fun i hi => absurd hi (by omega), rfl, fun i hi => absurd hi (by omega)⟩
  · have hkn : c (k n) ≠ 0 := by
      intro e
      have := halt (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, e, mul_zero] at this
      exact lt_irrefl _ this
    have hle : k n ≤ js := by
      by_contra hh
      push Not at hh
      exact hkn (hz _ hh hkm)
    rcases lt_or_gt_of_ne (mul_ne_zero hkn hc) with hneg | hpos
    · left
      have hlt : k n < js := by
        rcases Nat.lt_or_eq_of_le hle with l | e
        · exact l
        · rw [e] at hneg
          nlinarith [mul_self_nonneg (c js)]
      refine ⟨fun i => if i ≤ n then k i else js, fun i hi => ?_, ?_, fun i hi => ?_⟩
      · dsimp only
        by_cases hin : i + 1 ≤ n
        · rw [ite_eq_left (show i ≤ n by omega), ite_eq_left hin]
          exact hk i (by omega)
        · rw [ite_eq_left (show i ≤ n by omega), ite_eq_right hin, show i = n by omega]
          exact hlt
      · dsimp only
        rw [ite_eq_right (show ¬ (n + 1 ≤ n) by omega)]
        exact hjs
      · dsimp only
        by_cases hin : i + 1 ≤ n
        · rw [ite_eq_left (show i ≤ n by omega), ite_eq_left hin]
          exact halt i (by omega)
        · rw [ite_eq_left (show i ≤ n by omega), ite_eq_right hin, show i = n by omega]
          exact hneg
    · right
      refine ⟨fun i => if i < n then k i else js, fun i hi => ?_, ?_, fun i hi => ?_⟩
      · dsimp only
        rw [ite_eq_left hi]
        by_cases hin : i + 1 < n
        · rw [ite_eq_left hin]
          exact hk i hi
        · rw [ite_eq_right hin]
          have := hk i hi
          rw [show i + 1 = n by omega] at this
          omega
      · dsimp only
        rw [ite_eq_right (lt_irrefl n)]
      · dsimp only
        rw [ite_eq_left hi]
        by_cases hin : i + 1 < n
        · rw [ite_eq_left hin]
          exact halt i hi
        · rw [ite_eq_right hin]
          have := halt i hi
          rw [show i + 1 = n by omega] at this
          exact sgn3 this hpos

/-! ## Laguerre, in the forms used below -/

theorem laguerre_any {m n : ℕ} {β l : ℕ → ℝ} (hl : ∀ i j, i < j → j < m → l i < l j)
    (hm : 0 < m) (p : ℕ → ℝ) (hp : ∀ i < n, p i < p (i + 1))
    (halt : ∀ i < n, Ex m β l (p i) * Ex m β l (p (i + 1)) < 0) : AltS β m n := by
  rcases n with _ | n
  · exact ⟨fun _ => 0, fun i hi => absurd hi (by omega), hm, fun i hi => absurd hi (by omega)⟩
  · exact laguerre n m β l hl ⟨p, hp, halt⟩

/-- If the last value has the sign opposite to the last nonzero coefficient, one more
alternation is available far to the right. -/
theorem laguerre_end {m n : ℕ} {β l : ℕ → ℝ} (hl : ∀ i j, i < j → j < m → l i < l j)
    {js : ℕ} (hjs : js < m) (hβ : β js ≠ 0) (hz : ∀ j, js < j → j < m → β j = 0)
    (p : ℕ → ℝ) (hp : ∀ i < n, p i < p (i + 1))
    (halt : ∀ i < n, Ex m β l (p i) * Ex m β l (p (i + 1)) < 0)
    (hend : Ex m β l (p n) * β js < 0) : AltS β m (n + 1) := by
  obtain ⟨τ, hτ, hpos⟩ := eventually_sign m β l hl js hjs hβ hz (p n + 1)
  apply laguerre n m β l hl
  refine ⟨fun i => if i ≤ n then p i else τ, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    by_cases hin : i + 1 ≤ n
    · rw [ite_eq_left (show i ≤ n by omega), ite_eq_left hin]
      exact hp i (by omega)
    · rw [ite_eq_left (show i ≤ n by omega), ite_eq_right hin, show i = n by omega]
      linarith
  · dsimp only
    by_cases hin : i + 1 ≤ n
    · rw [ite_eq_left (show i ≤ n by omega), ite_eq_left hin]
      exact halt i (by omega)
    · rw [ite_eq_left (show i ≤ n by omega), ite_eq_right hin, show i = n by omega]
      exact sgn1 hend hpos

/-! ## The strict recursion and the transfer of alternations from `X` to `u` -/

/-- The recursion of Stage 396 together with `X_t = 0 ⇒ E_{t+1} + r_t u_t = 0`. -/
structure RecS (N : ℕ) (X E u r : ℕ → ℝ) : Prop where
  base : Rec N X E u r
  f_zero : ∀ t, 1 ≤ t → t ≤ N → X t = 0 → E (t + 1) + r t * u t = 0

theorem RecS.neg {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) :
    RecS N (fun t => -X t) (fun t => -E t) (fun t => -u t) r := by
  refine ⟨h.base.neg, fun t h1 h2 hx => ?_⟩
  have hx' : X t = 0 := by simpa using hx
  have := h.f_zero t h1 h2 hx'
  simp only [mul_neg]
  linarith

/-- Strictly negative response propagates backwards through non-positive forcing. -/
theorem back_strict {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) {t t' : ℕ} (ht : 1 ≤ t)
    (htt : t ≤ t') (ht' : t' ≤ N) (hX : X t' < 0) (hu : ∀ k, t ≤ k → k < t' → u k ≤ 0) :
    X t < 0 := by
  suffices H : ∀ d, d ≤ t' - t → X (t' - d) < 0 by
    have := H (t' - t) le_rfl
    rwa [show t' - (t' - t) = t by omega] at this
  intro d
  induction d with
  | zero => intro _; simpa using hX
  | succ d ih =>
    intro hd
    have hk := ih (by omega)
    rw [show t' - d = (t' - (d + 1)) + 1 by omega] at hk
    set k := t' - (d + 1) with hk_def
    have hE : E (k + 1) < 0 := by
      by_contra hh
      push Not at hh
      have := (h.base.e_nonneg (k + 1) (by omega) (by omega)).mpr hh
      linarith
    have hF : E (k + 1) + r k * u k < 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (h.base.pos k (by omega) (by omega)).le
        (hu k (by omega) (by omega))
      linarith
    have hle := h.base.f_nonpos k (by omega) (by omega) hF.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · have := h.f_zero k (by omega) (by omega) heq
      linarith

theorem ex_block {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) {t t' : ℕ} (ht : 1 ≤ t)
    (htt : t < t') (ht' : t' ≤ N) (hX : X t * X t' < 0) :
    ∃ k, t ≤ k ∧ k < t' ∧ 0 < u k * X t := by
  by_contra hc
  push Not at hc
  have hne : X t ≠ 0 := by
    intro e
    rw [e, zero_mul] at hX
    exact lt_irrefl _ hX
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hX' : 0 < X t' := by
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hn.le hh]
    have := back_strict h.neg ht htt.le ht' (show -X t' < 0 by linarith) (fun k h1 h2 => by
      have := hc k h1 h2
      show -u k ≤ 0
      by_contra hh
      push Not at hh
      nlinarith [mul_pos_of_neg_of_neg (show u k < 0 by linarith) hn])
    have : -X t < 0 := this
    linarith
  · have hX' : X t' < 0 := by
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hp.le hh]
    have := back_strict h ht htt.le ht' hX' (fun k h1 h2 => by
      have := hc k h1 h2
      by_contra hh
      push Not at hh
      nlinarith [mul_pos hh hp])
    linarith

theorem ex_tail {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) {t : ℕ} (ht : 1 ≤ t)
    (ht' : t ≤ N) (hX : X t ≠ 0) : ∃ k, t ≤ k ∧ k ≤ N ∧ 0 < u k * X t := by
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hX with hn | hp
  · have := back_nonneg h.base t ht (fun k h1 h2 => by
      have := hc k h1 h2
      by_contra hh
      push Not at hh
      nlinarith [mul_pos_of_neg_of_neg hh hn]) t le_rfl ht'
    linarith
  · have := back_nonpos h.base t ht (fun k h1 h2 => by
      have := hc k h1 h2
      by_contra hh
      push Not at hh
      nlinarith [mul_pos hh hp]) t le_rfl ht'
    linarith

/-- **Transfer (T).** An alternation of `X` on dates `1..N` gives an alternation of the
forcing `u` of the same length, with the same final sign. -/
theorem transfer {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) (n : ℕ) (t : ℕ → ℕ)
    (hmono : ∀ i < n, t i < t (i + 1)) (h0 : 1 ≤ t 0) (hn : t n ≤ N)
    (halt : ∀ i < n, X (t i) * X (t (i + 1)) < 0) (hlast : X (t n) ≠ 0) :
    ∃ k : ℕ → ℕ, (∀ i < n, k i < k (i + 1)) ∧ 1 ≤ k 0 ∧ k n ≤ N ∧
      (∀ i < n, u (k i) * u (k (i + 1)) < 0) ∧ 0 < u (k n) * X (t n) := by
  have hle : ∀ i ≤ n, 1 ≤ t i ∧ t i ≤ N := fun i hi =>
    ⟨le_trans h0 (mono_le hmono 0 i (Nat.zero_le _) hi), le_trans (mono_le hmono i n hi le_rfl) hn⟩
  have hblk : ∀ i, i < n → ∃ k, t i ≤ k ∧ k < t (i + 1) ∧ 0 < u k * X (t i) := fun i hi =>
    ex_block h (hle i hi.le).1 (hmono i hi) (hle (i + 1) hi).2 (halt i hi)
  choose! kb hkb using hblk
  obtain ⟨kn, hkn1, hkn2, hkn3⟩ := ex_tail h (hle n le_rfl).1 hn hlast
  have hval : ∀ i ≤ n, t i ≤ (if i < n then kb i else kn) ∧
      0 < u (if i < n then kb i else kn) * X (t i) := by
    intro i hi
    by_cases hin : i < n
    · rw [ite_eq_left hin]
      exact ⟨(hkb i hin).1, (hkb i hin).2.2⟩
    · rw [ite_eq_right hin, show i = n by omega]
      exact ⟨hkn1, hkn3⟩
  refine ⟨fun i => if i < n then kb i else kn, fun i hi => ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · dsimp only
    rw [ite_eq_left hi]
    exact lt_of_lt_of_le (hkb i hi).2.1 (hval (i + 1) hi).1
  · exact le_trans (hle 0 (Nat.zero_le _)).1 (hval 0 (Nat.zero_le _)).1
  · dsimp only
    rw [ite_eq_right (lt_irrefl n)]
    exact hkn2
  · exact sgn4 (halt i hi) (hval i hi.le).2 (hval (i + 1) hi).2
  · dsimp only
    rw [ite_eq_right (lt_irrefl n)]
    exact hkn3

/-! ## Core -/

/-- **Core (any number of patience values).** A strict backward secant recursion whose
forcing is `u_t = Σ_j -(Q_j D(B_j)) B_j^t` with distinct `B_j > 0`, `Q_j ≥ 0`,
`D(b) = Σ_k b^k X_k`, has `X = 0`. -/
theorem core_general {N : ℕ} {X E u r : ℕ → ℝ} (h : RecS N X E u r) (hX0 : X 0 = 0)
    {m : ℕ} {B Q : ℕ → ℝ} (hB : ∀ j < m, 0 < B j) (hBm : ∀ i j, i < j → j < m → B i < B j)
    (hQ : ∀ j < m, 0 ≤ Q j)
    (hu : ∀ t, u t = ∑ j ∈ range m, -(Q j * ∑ k ∈ range (N + 1), B j ^ k * X k) * B j ^ t) :
    ∀ t, 1 ≤ t → t ≤ N → X t = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun b => ∑ k ∈ range (N + 1), b ^ k * X k := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun j => Q j * D (B j) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun j => -d j := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℝ, l = fun j => Real.log (B j) := ⟨_, rfl⟩
  obtain ⟨lN, hlN⟩ : ∃ lN : ℕ → ℝ, lN = fun k : ℕ => (k : ℝ) := ⟨_, rfl⟩
  have hdj : ∀ j, d j = Q j * D (B j) := fun j => by rw [hd]
  have hβj : ∀ j, β j = -d j := fun j => by rw [hβ]
  have hlinc : ∀ i j, i < j → j < m → l i < l j := fun i j hij hj => by
    rw [hl]
    exact Real.log_lt_log (hB i (by omega)) (hBm i j hij hj)
  have hlNinc : ∀ i j, i < j → j < N + 1 → lN i < lN j := fun i j hij _ => by
    rw [hlN]
    show (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  have hpow : ∀ b : ℝ, 0 < b → ∀ s : ℕ, b ^ s = Real.exp (Real.log b * s) := fun b hb s => by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb]
  have huEx : ∀ t : ℕ, u t = Ex m β l t := by
    intro t
    rw [hu t]
    unfold Ex
    refine sum_congr rfl fun j hj => ?_
    rw [hpow (B j) (hB j (mem_range.mp hj)) t]
    simp only [hβ, hd, hD, hl]
  have hDEx : ∀ j < m, Ex (N + 1) X lN (l j) = D (B j) := by
    intro j hj
    unfold Ex
    simp only [hD, hl, hlN]
    refine sum_congr rfl fun k _ => ?_
    rw [hpow (B j) (hB j hj) k, mul_comm (Real.log (B j))]
    ring
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht01, ht0N, hXt0⟩ := hcon
  -- the class valuations do not all vanish
  have hdne : ∃ j, j < m ∧ d j ≠ 0 := by
    by_contra hh
    push Not at hh
    have hu0 : ∀ k, u k = 0 := fun k => by
      rw [huEx k]
      unfold Ex
      exact sum_eq_zero fun j hj => by rw [hβj, hh j (mem_range.mp hj)]; simp
    exact hXt0 (le_antisymm (back_nonpos h.base 1 le_rfl (fun k _ _ => (hu0 k).le) t0 ht01 ht0N)
      (back_nonneg h.base 1 le_rfl (fun k _ _ => (hu0 k).ge) t0 ht01 ht0N))
  obtain ⟨j0, hj0m, hj0⟩ := hdne
  have hm : 0 < m := by omega
  obtain ⟨js, hjsm, hjs, hjz⟩ := last_nonzero hj0m hj0
  obtain ⟨ks, hksN, hXks, hXz⟩ := last_nonzero (show t0 < N + 1 by omega) hXt0
  have hks1 : 1 ≤ ks := by
    by_contra hh
    rw [show ks = 0 by omega] at hXks
    exact hXks hX0
  have hQjs : 0 < Q js := lt_of_le_of_ne (hQ js hjsm) (fun e => hjs (by rw [hdj, ← e, zero_mul]))
  have hDjs : D (B js) ≠ 0 := fun e => hjs (by rw [hdj, e, mul_zero])
  have hβjs : β js ≠ 0 := by rw [hβj]; exact neg_ne_zero.mpr hjs
  have hβz : ∀ j, js < j → j < m → β j = 0 := fun j h1 h2 => by
    rw [hβj, hjz j h1 h2, neg_zero]
  -- the maximal number of alternations of the class valuations
  have hP0 : AltS d m 0 :=
    ⟨fun _ => 0, fun i hi => absurd hi (by omega), hm, fun i hi => absurd hi (by omega)⟩
  obtain ⟨r, hr, hr1⟩ : ∃ r, AltS d m r ∧ ¬ AltS d m (r + 1) := by
    refine ⟨Nat.findGreatest (fun n => AltS d m n) m,
      Nat.findGreatest_spec (P := fun n => AltS d m n) (Nat.zero_le _) hP0, ?_⟩
    intro hA
    by_cases hle : Nat.findGreatest (fun n => AltS d m n) m + 1 ≤ m
    · exact Nat.findGreatest_is_greatest (P := fun n => AltS d m n) (Nat.lt_succ_self _) hle hA
    · have := alt_lt hA
      omega
  -- (S1): `r + 1` alternations of `X` are impossible
  have S1 : AltS X (N + 1) (r + 1) → False := by
    rintro ⟨t, ht, htN, halt⟩
    have hlast : X (t (r + 1)) ≠ 0 := by
      intro e
      have := halt r (by omega)
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
    have hnz := ne_of_alt halt hlast
    have h0 : 1 ≤ t 0 := by
      by_contra hh
      exact hnz 0 (Nat.zero_le _) (by rw [show t 0 = 0 by omega]; exact hX0)
    obtain ⟨k, hk, _, _, hkalt, _⟩ := transfer h (r + 1) t ht h0 (by omega) halt hlast
    apply hr1
    apply altS_of_neg hβj
    apply laguerre_any hlinc hm (fun i => (k i : ℝ)) (fun i hi => by exact_mod_cast hk i hi)
    intro i hi
    rw [← huEx, ← huEx]
    exact hkalt i hi
  -- (S2): `r` alternations of `X` ending at its last nonzero entry with the sign of `D(B_js)`
  have S2 : ∀ kx : ℕ → ℕ, (∀ i < r, kx i < kx (i + 1)) → kx r = ks →
      (∀ i < r, X (kx i) * X (kx (i + 1)) < 0) → 0 < D (B js) * X ks → False := by
    intro kx hkx hkxr hkxalt hsg
    have hnz := ne_of_alt hkxalt (by rw [hkxr]; exact hXks)
    have h0 : 1 ≤ kx 0 := by
      by_contra hh
      exact hnz 0 (Nat.zero_le _) (by rw [show kx 0 = 0 by omega]; exact hX0)
    obtain ⟨k, hk, _, _, hkalt, hkend⟩ :=
      transfer h r kx hkx h0 (by rw [hkxr]; omega) hkxalt (hnz r le_rfl)
    rw [hkxr] at hkend
    apply hr1
    apply altS_of_neg hβj
    apply laguerre_end hlinc hjsm hβjs hβz (fun i => (k i : ℝ))
      (fun i hi => by exact_mod_cast hk i hi)
      (fun i hi => by rw [← huEx, ← huEx]; exact hkalt i hi)
    show Ex m β l (k r) * β js < 0
    rw [← huEx]
    have haD : 0 < u (k r) * D (B js) := sgn2 hkend hsg
    have hβD : β js * D (B js) < 0 := by
      rw [hβj, hdj]
      nlinarith [mul_pos hQjs (mul_self_pos.mpr hDjs)]
    have := sgn1 hβD haD
    linarith [mul_comm (β js) (u (k r))]
  -- the alternations of `d` seen through `D`
  obtain hA | ⟨kd, hkd, hkdr, hkdalt⟩ := end_adjust hjsm hjs hjz hr
  · exact hr1 hA
  have hkdm : ∀ i ≤ r, kd i < m := fun i hi => by
    have := mono_le hkd i r hi le_rfl
    omega
  have hDalt : ∀ i < r, Ex (N + 1) X lN (l (kd i)) * Ex (N + 1) X lN (l (kd (i + 1))) < 0 := by
    intro i hi
    rw [hDEx _ (hkdm i (by omega)), hDEx _ (hkdm (i + 1) (by omega))]
    have := hkdalt i hi
    rw [hdj, hdj] at this
    exact sgnQ (hQ _ (hkdm i (by omega))) (hQ _ (hkdm (i + 1) (by omega))) this
  have hlkd : ∀ i < r, l (kd i) < l (kd (i + 1)) := fun i hi =>
    hlinc _ _ (hkd i hi) (hkdm (i + 1) (by omega))
  have hDpt : Ex (N + 1) X lN (l (kd r)) = D (B js) := by
    rw [hkdr]
    exact hDEx js hjsm
  rcases lt_or_gt_of_ne (mul_ne_zero hDjs hXks) with hneg | hpos
  · exact S1 (laguerre_end hlNinc hksN hXks hXz (fun i => l (kd i)) hlkd hDalt
      (by show Ex (N + 1) X lN (l (kd r)) * X ks < 0; rw [hDpt]; exact hneg))
  · have hAX : AltS X (N + 1) r :=
      laguerre_any hlNinc (by omega) (fun i => l (kd i)) hlkd hDalt
    obtain hA | ⟨kx, hkx, hkxr, hkxalt⟩ := end_adjust hksN hXks hXz hAX
    · exact S1 hA
    · exact S2 kx hkx hkxr hkxalt hpos

/-! ## The model -/

variable {H : Type*} [Fintype H]

/-- **Stage 397 (draft), abstract form.** Any patience profile `b h > 0`, any `0 < κ < 1`,
any horizon: the fixed point of the stage-364 system is unique. -/
theorem unique_fix_general (N : ℕ) (π b : H → ℝ) (hbpos : ∀ h, 0 < b h) (hπ : ∀ h, 0 ≤ π h)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ρ ρ' : ℕ → ℝ) (hf : IsFix N π (fun h k => b h ^ k) κ ρ)
    (hf' : IsFix N π (fun h k => b h ^ k) κ ρ') :
    ∀ k ≤ N, ρ' k = ρ k := by
  classical
  obtain ⟨h0, hρ, hfix⟩ := hf
  obtain ⟨h0', hρ', hfix'⟩ := hf'
  have hc : ∀ h k, 0 ≤ (fun h k => b h ^ k) h k := fun h k => pow_nonneg (hbpos h).le k
  have hc0 : ∀ h, 0 < (fun h (k : ℕ) => b h ^ k) h 0 := fun h => by simp
  obtain ⟨Y, hYd⟩ : ∃ Y : H → ℝ, Y = fun h => Tc N (fun k => b h ^ k) ρ 0 := ⟨_, rfl⟩
  obtain ⟨Y', hYd'⟩ : ∃ Y' : H → ℝ, Y' = fun h => Tc N (fun k => b h ^ k) ρ' 0 := ⟨_, rfl⟩
  have hY : ∀ h, 0 < Y h := fun h => by rw [hYd]; exact Tc_pos (hc h) (hc0 h) ρ hρ
  have hY' : ∀ h, 0 < Y' h := fun h => by rw [hYd']; exact Tc_pos (hc h) (hc0 h) ρ' hρ'
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → ℝ, W = fun t => ∑ h, π h / Y h * b h ^ t := ⟨_, rfl⟩
  obtain ⟨W', hWd'⟩ : ∃ W' : ℕ → ℝ, W' = fun t => ∑ h, π h / Y' h * b h ^ t := ⟨_, rfl⟩
  have hGstep : ∀ (σ : ℕ → ℝ) (V : ℕ → ℝ) (YY : H → ℝ),
      (YY = fun h => Tc N (fun k => b h ^ k) σ 0) →
      (V = fun t => ∑ h, π h / YY h * b h ^ t) →
      ∀ t ≤ N, G N π (fun h k => b h ^ k) σ t
        = V t * σ t + G N π (fun h k => b h ^ k) σ (t + 1) := by
    intro σ V YY hYY hV t ht
    unfold G
    rw [hV, hYY]
    simp only
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [Tc_step N _ σ ht]
    ring
  have hG1 := hGstep ρ W Y hYd hWd
  have hG1' := hGstep ρ' W' Y' hYd' hWd'
  have hGend : ∀ σ : ℕ → ℝ, G N π (fun h k => b h ^ k) σ (N + 1) = 0 := by
    intro σ; unfold G; simp [Tc_end]
  set p := κ⁻¹ with hpd
  have hp : 1 < p := (one_lt_inv₀ hκ0).mpr hκ1
  have hpow : ∀ (σ : ℕ → ℝ), (∀ k ≤ N, 0 < σ k) →
      (∀ t, 1 ≤ t → t ≤ N → σ t = G N π (fun h k => b h ^ k) σ t ^ κ) →
      ∀ t, 1 ≤ t → t ≤ N → σ t ^ p = G N π (fun h k => b h ^ k) σ t := by
    intro σ hσ hfx t h1 h2
    rw [hfx t h1 h2]
    exact Real.rpow_rpow_inv (G_nonneg hπ hc σ hσ t) hκ0.ne'
  have hP := hpow ρ hρ hfix
  have hP' := hpow ρ' hρ' hfix'
  set X : ℕ → ℝ := fun t => ρ' t - ρ t with hX
  set E : ℕ → ℝ := fun t =>
    G N π (fun h k => b h ^ k) ρ' t - G N π (fun h k => b h ^ k) ρ t with hE
  set u : ℕ → ℝ := fun t => W' t - W t with hu
  have hw : ∀ t, 1 ≤ t → t ≤ N → W t * ρ t ≤ ρ t ^ p := by
    intro t h1 h2
    rw [hP t h1 h2, hG1 t h2]
    linarith [G_nonneg hπ hc ρ hρ (t + 1)]
  have hid : ∀ t, 1 ≤ t → t ≤ N →
      E (t + 1) + ρ' t * u t = ρ' t ^ p - ρ t ^ p - W t * (ρ' t - ρ t) := by
    intro t h1 h2
    simp only [hE, hu]
    rw [hP t h1 h2, hP' t h1 h2, hG1 t h2, hG1' t h2]
    ring
  have hrec : RecS N X E u ρ' := by
    refine ⟨⟨fun t _ h2 => hρ' t h2, by simp only [hE, hGend]; ring, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t h1 h2
      simp only [hX, hE, sub_nonneg]
      rw [← hP t h1 h2, ← hP' t h1 h2]
      exact (Real.rpow_le_rpow_iff (hρ t h2).le (hρ' t h2).le (by linarith)).symm
    · intro t h1 h2
      simp only [hX, hE, sub_nonpos]
      rw [← hP t h1 h2, ← hP' t h1 h2]
      exact (Real.rpow_le_rpow_iff (hρ' t h2).le (hρ t h2).le (by linarith)).symm
    · intro t h1 h2 hf
      rw [hid t h1 h2] at hf
      simp only [hX, sub_nonneg]
      exact (key (hρ t h2) (hρ' t h2) hp (hw t h1 h2)).1 hf
    · intro t h1 h2 hf
      rw [hid t h1 h2] at hf
      simp only [hX, sub_nonpos]
      exact (key (hρ t h2) (hρ' t h2) hp (hw t h1 h2)).2 hf
    · intro t h1 h2 hx
      have e : ρ' t = ρ t := by simp only [hX] at hx; linarith
      rw [hid t h1 h2, e]
      ring
  have hX0 : X 0 = 0 := by simp only [hX, h0, h0', sub_self]
  set D : ℝ → ℝ := fun β => ∑ k ∈ range (N + 1), β ^ k * X k with hD
  have hYdiff : ∀ h, Y' h - Y h = D (b h) := by
    intro h
    simp only [hYd, hYd', hD, hX, Tc, range_eq_Ico]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  set q : H → ℝ := fun h => π h / (Y h * Y' h) with hq
  have hqnn : ∀ h, 0 ≤ q h := fun h => div_nonneg (hπ h) (mul_pos (hY h) (hY' h)).le
  have hda : ∀ h, π h / Y' h - π h / Y h = -(q h * D (b h)) := by
    intro h
    rw [← hYdiff h]
    simp only [hq]
    have h1 := (hY h).ne'
    have h2 := (hY' h).ne'
    field_simp
    ring
  have hu_sum : ∀ t, u t = ∑ h, -(q h * D (b h)) * b h ^ t := by
    intro t
    simp only [hu, hWd, hWd']
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← hda h]
    ring
  -- group households by patience value and sort the distinct values
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = univ.image b := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → ℝ,
      B = fun j => if hj : j < S.card then S.orderEmbOfFin rfl ⟨j, hj⟩ else 1 := ⟨_, rfl⟩
  have hBval : ∀ j (hj : j < S.card), B j = S.orderEmbOfFin rfl ⟨j, hj⟩ := fun j hj => by
    rw [hBd]
    dsimp only
    rw [dite_eq_left hj]
  have hBpos : ∀ j < S.card, 0 < B j := fun j hj => by
    have hmem : B j ∈ S := by rw [hBval j hj]; exact S.orderEmbOfFin_mem rfl _
    rw [hS] at hmem
    obtain ⟨h, _, e⟩ := mem_image.mp hmem
    rw [← e]
    exact hbpos h
  have hBm : ∀ i j, i < j → j < S.card → B i < B j := fun i j hij hj => by
    rw [hBval i (by omega), hBval j hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  have hre : ∀ g : ℝ → ℝ, ∑ v ∈ S, g v = ∑ j ∈ range S.card, g (B j) := by
    intro g
    have e1 : ∑ v ∈ S, g v = ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) := by
      conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl]
      rw [sum_map]
      rfl
    rw [e1, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [hBval i i.2]
  have hgroup : ∀ t : ℕ, ∑ h, -(q h * D (b h)) * b h ^ t
      = ∑ v ∈ S, -((∑ h ∈ univ.filter (fun h => b h = v), q h) * D v) * v ^ t := by
    intro t
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := b)
      (fun h _ => by rw [hS]; exact mem_image_of_mem b (mem_univ h))]
    refine sum_congr rfl fun v _ => ?_
    rw [show ∑ h ∈ univ.filter (fun h => b h = v), -(q h * D (b h)) * b h ^ t
        = ∑ h ∈ univ.filter (fun h => b h = v), q h * (-(D v) * v ^ t) from
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]; ring, ← sum_mul]
    ring
  have hu' : ∀ t, u t = ∑ j ∈ range S.card,
      -((∑ h ∈ univ.filter (fun h => b h = B j), q h) *
        ∑ k ∈ range (N + 1), B j ^ k * X k) * B j ^ t := by
    intro t
    rw [hu_sum t, hgroup t, hre]
  have hcore := core_general (B := B) (Q := fun j => ∑ h ∈ univ.filter (fun h => b h = B j), q h)
    hrec hX0 hBpos hBm (fun j _ => sum_nonneg fun h _ => hqnn h) hu'
  intro k hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, h0, h0']
  · have := hcore k hk0 hk
    simp only [hX] at this
    linarith

/-- **Stage 397 (draft).** No issuance, any patience profile `b h > 0` (any number of
distinct values), any `γ > 1`, any horizon `N`: any two equilibria with positive returns
coincide at every date. -/
theorem unique_noissuance_general (σ c γ : ℝ) (b x0 : H → ℝ)
    (hγ1 : 1 < γ) (hbpos : ∀ h, 0 < b h) (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hb0 : ∀ h, 0 ≤ b h := fun h => (hbpos h).le
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fix_general N x0 b hbpos hx0 ((γ - 1) / γ) (div_pos (by linarith) hγ0)
    (by rw [div_lt_one hγ0]; linarith) _ _
    (eq_to_fix σ c γ b x0 hb0 N x Q he hQ) (eq_to_fix σ c γ b x0 hb0 N x' Q' he' hQ')

end PathUniquenessGeneral

#print axioms PathUniquenessGeneral.end_adjust
#print axioms PathUniquenessGeneral.laguerre_end
#print axioms PathUniquenessGeneral.back_strict
#print axioms PathUniquenessGeneral.transfer
#print axioms PathUniquenessGeneral.core_general
#print axioms PathUniquenessGeneral.unique_fix_general
#print axioms PathUniquenessGeneral.unique_noissuance_general
