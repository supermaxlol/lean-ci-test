import DividendFloor
import FormedCycle

/-! Stage 796 (draft): the reserve floor without output in every state, and the least formation contribution that
attains it.

792 derives the fund floor from primitives, but needs every issue to yield at least `r₀ > 0` in EVERY state, and
788 (`dividend_zero_of_fail`) shows that this cannot be dropped state by state: in a joint-failure state the dividend
is zero. Here the per-state requirement is replaced by recurrence along the path.

(i)   `seq_floor`: a nonnegative sequence that keeps at least the share `c ∈ [0, 1]` of its value every date and
      reaches `d` at least once in every window of `k` dates stays at or above `c^(k−1) · min(B₀, d)` forever.
(ii)  `recurrent_floor`: the yield floor may depend on the state, `r₀(s) ≥ 0`, and may be ZERO (joint failure).
      Call `s` productive if `r₀(s) ≥ r̄ > 0`. If, along the path, a productive date is executed at least once in
      every `k` dates, the fund never falls below `c^(k−1) · min(B₀, d)`, with `c = (1 − ρ)(1 − κ)` and
      `d = g₀ r̄ min(k₀, m/Q̄)`. Joint-failure dates in between are allowed, in any pattern.
(iii) `recurrent_income_floor`: every household's reserve income then stays at least `ω_h ρ c^(k−1) min(B₀, d) > 0`
      at every date. The floor does not decay with time.
(iv)  `seed_fund_mono`, `seed_savings_anti`: at formation (791) the contribution `τ₀` moves resources one for one
      from buyers' date-1 savings to the fund: the seed fund rises and total savings fall, strictly, with `τ₀`.
(v)   `least_seed`, `least_seed_floor`: for any target `T` (e.g. the `d` of (ii), or 788's `d/(1 − c)`), the seed
      fund reaches `T` exactly when `τ₀ ≥ τ₀* = (T − max(B − L, 0)) / Σ res`. So `τ₀*` (or any `τ₀` if the buffer
      alone reaches `T`) is the least contribution that maximises the guaranteed floor `min(B₀, T)`: a higher `τ₀`
      leaves that floor unchanged and only lowers savings. This is the optimum under the stated criterion "least
      burden on buyers subject to the largest guaranteed reserve floor"; it is a choice of criterion, not welfare.

Sharp: `dividend_zero_of_fail` (788) still holds; a path with NO executed productive date after some point keeps
only 787's geometric floor. Recurrence is a property of the realised path (or of the shock law); it is assumed here,
not derived. Held (uncertified) dates earn nothing, so the recurrence counts executed productive dates. Not claimed:
welfare-optimal `τ₀`; the loss `L` of 791 is the realised operating loss, an outcome and not a policy, so there is
nothing to choose there. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace RecurrentFloor
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DividendFloor

/-- `B (n + j) ≥ c^j B n` when every date keeps the share `c`. -/
theorem seq_keep {B : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hkeep : ∀ n, c * B n ≤ B (n + 1)) (n j : ℕ) :
    c ^ j * B n ≤ B (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc c ^ (j + 1) * B n = c * (c ^ j * B n) := by ring
        _ ≤ c * B (n + j) := mul_le_mul_of_nonneg_left ih hc0
        _ ≤ B (n + j + 1) := hkeep _

/-- (i) The window floor for a real sequence. -/
theorem seq_floor {B : ℕ → ℝ} {c d : ℝ} {k : ℕ} (hk : 0 < k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (hB : ∀ n, 0 ≤ B n) (hkeep : ∀ n, c * B n ≤ B (n + 1))
    (hhit : ∀ n, ∃ i, n ≤ i ∧ i < n + k ∧ d ≤ B (i + 1)) (t : ℕ) :
    c ^ (k - 1) * min (B 0) d ≤ B t := by
  have hm0 : 0 ≤ min (B 0) d := le_min (hB 0) hd
  by_cases ht : t < k
  · have h1 : c ^ (k - 1) ≤ c ^ t := pow_le_pow_of_le_one hc0 hc1 (by omega)
    have h2 := seq_keep hc0 hkeep 0 t
    rw [zero_add] at h2
    calc c ^ (k - 1) * min (B 0) d ≤ c ^ t * min (B 0) d := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ c ^ t * B 0 := mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hc0 _)
      _ ≤ B t := h2
  · obtain ⟨i, hi1, hi2, hdi⟩ := hhit (t - k)
    have h1 : c ^ (k - 1) ≤ c ^ (t - (i + 1)) := pow_le_pow_of_le_one hc0 hc1 (by omega)
    have h2 := seq_keep hc0 hkeep (i + 1) (t - (i + 1))
    rw [show i + 1 + (t - (i + 1)) = t by omega] at h2
    calc c ^ (k - 1) * min (B 0) d ≤ c ^ (t - (i + 1)) * d :=
          mul_le_mul h1 (min_le_right _ _) hm0 (pow_nonneg hc0 _)
      _ ≤ c ^ (t - (i + 1)) * B (i + 1) := mul_le_mul_of_nonneg_left hdi (pow_nonneg hc0 _)
      _ ≤ B t := h2

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype Sx] [Fintype J] in
theorem c_bounds (hr : Ok r) : 0 < (1 - r.ρ) * (1 - r.κ) ∧ (1 - r.ρ) * (1 - r.κ) ≤ 1 := by
  refine ⟨factor_pos hr, ?_⟩
  have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
  have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
  nlinarith [hr.hρ0, hr.hρ1]

omit [Fintype J] in
/-- (ii) The fund floor when productive dates recur, with joint failure allowed in between. -/
theorem recurrent_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m : ℝ} {r0 : Sx → ℝ} (hk00 : 0 ≤ k0) (hQ : 0 < Qb) (hg0 : 0 ≤ g0)
    (hrbar : 0 ≤ rbar) (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) {k : ℕ} (hk0 : 0 < k)
    (hrec : ∀ n, ∃ i, n ≤ i ∧ i < n + k ∧ rbar ≤ r0 (σ i) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ i) (ξ i) (σ i)) (t : ℕ) :
    ((1 - r.ρ) * (1 - r.κ)) ^ (k - 1) * min p0.2 (g0 * rbar * min k0 (m / Qb))
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).2 := by
  have hg : ∀ p ξ j, 0 ≤ g p ξ j := fun p ξ j => hg0.trans (hgf p ξ j)
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  obtain ⟨hc0, hc1⟩ := c_bounds hr
  have hd : 0 ≤ g0 * rbar * min k0 (m / Qb) :=
    mul_nonneg (mul_nonneg hg0 hrbar) (le_min hk00 (div_nonneg hm0 hQ.le))
  have hkeep : ∀ n, (1 - r.ρ) * (1 - r.κ) * (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ (n + 1)).2 := by
    intro n
    rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
    · obtain ⟨x, -, hD, hB⟩ := return_lower hr hg (hok n) hs
      linarith
    · rw [he]; exact mul_le_of_le_one_left (hok n).2.le hc1
  have hhit : ∀ n, ∃ i, n ≤ i ∧ i < n + k ∧ g0 * rbar * min k0 (m / Qb)
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ (i + 1)).2 := by
    intro n
    obtain ⟨i, h1, h2, hgood, hcert⟩ := hrec n
    refine ⟨i, h1, h2, ?_⟩
    rcases hst i with ⟨-, hs⟩ | ⟨hnc, -⟩
    · obtain ⟨x, hx, -, hB⟩ := return_lower hr hg (hok i) hs
      set p := GatedPath.gpath (RStep Av P r g) cert p0 ξ σ i
      have hD := dividend_primitive (A := Av p.1.2.1) hx (P p.1.2.1 (ξ i) p.1.2.2).hθ hQ
        (hk p.1.2.1 (ξ i) p.1.2.2) (hQb p.1.2.1 (ξ i) p.1.2.2) hg0 (hr0 (σ i))
        (hgf p (ξ i)) (s := σ i) (fun j => hRf p.1.2.1 (ξ i) p.1.2.2 (σ i) j)
      have hS : ∀ h, m ≤ p.1.1 h := fun h =>
        savings_lower hAv P hr hg hι hlam hInc hLam hm cert hp0 hS0 ξ σ i h
      obtain ⟨h0⟩ := ‹Nonempty Hh›
      have hsum : m ≤ ∑ h, p.1.1 h :=
        (hS h0).trans (single_le_sum (fun h _ => hm0.trans (hS h)) (mem_univ h0))
      have hmin : min k0 (m / Qb) ≤ min k0 ((∑ h, p.1.1 h) / Qb) :=
        min_le_min_left _ (div_le_div_of_nonneg_right hsum hQ.le)
      have h3 : g0 * rbar * min k0 (m / Qb) ≤ g0 * r0 (σ i) * min k0 ((∑ h, p.1.1 h) / Qb) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgood hg0) hmin
          (le_min hk00 (div_nonneg hm0 hQ.le)) (mul_nonneg hg0 (hr0 (σ i)))
      have h4 := mul_nonneg hc0.le (hok i).2.le
      linarith
    · exact absurd hcert hnc
  exact seq_floor (B := fun n => (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2) hk0 hc0.le hc1 hd
    (fun n => (hok n).2.le) hkeep hhit t

omit [Fintype J] in
/-- (iii) Reserve income keeps a positive floor that does not decay, with joint failure allowed. -/
theorem recurrent_income_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m : ℝ} {r0 : Sx → ℝ} (hk00 : 0 < k0) (hQ : 0 < Qb) (hg0 : 0 < g0)
    (hrbar : 0 < rbar) (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 < m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) {k : ℕ} (hk0 : 0 < k)
    (hrec : ∀ n, ∃ i, n ≤ i ∧ i < n + k ∧ rbar ≤ r0 (σ i) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ i) (ξ i) (σ i)) (t : ℕ) (h : Hh) :
    0 < r.ω h * (r.ρ * (((1 - r.ρ) * (1 - r.κ)) ^ (k - 1) * min p0.2 (g0 * rbar * min k0 (m / Qb)))) ∧
      r.ω h * (r.ρ * (((1 - r.ρ) * (1 - r.κ)) ^ (k - 1) * min p0.2 (g0 * rbar * min k0 (m / Qb))))
        ≤ yF r (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).2 h := by
  have hF := recurrent_floor hAv P hr hk00.le hQ hg0.le hrbar.le hr0 hι hlam hk hQb hRf hgf hInc hLam
    hm0.le hm cert hp0 hS0 ξ σ hk0 hrec t
  have hpos : 0 < ((1 - r.ρ) * (1 - r.κ)) ^ (k - 1) * min p0.2 (g0 * rbar * min k0 (m / Qb)) :=
    mul_pos (pow_pos (c_bounds hr).1 _) (lt_min hp0.2 (primitive_d_pos hk00 hQ hg0 hrbar hm0))
  refine ⟨mul_pos (hr.hω h) (mul_pos hr.hρ0 hpos), ?_⟩
  unfold yF
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hr.hρ0.le) (hr.hω h).le

end RecurrentFloor

/-! ### The least formation contribution attaining the guaranteed floor -/
namespace RecurrentFloor
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation FormedCycle

variable {I S J : Type*} [Fintype I] [Fintype S] [Fintype J]

omit [Fintype S] [Fintype J] in
/-- The seed fund as a function of the contribution. -/
theorem seed_fund (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 : ℝ) (X0 m0 : J → ℝ) :
    (seed Pl E a s L τ0 X0 m0).2 = max (Pl.buffer - L) 0 + τ0 * ∑ i, resources Pl E a s L i := rfl

omit [Fintype S] [Fintype J] in
/-- (iv) The seed fund rises strictly with `τ₀`. -/
theorem seed_fund_mono (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) (X0 m0 : J → ℝ)
    (hR : 0 < ∑ i, resources Pl E a s L i) {τ0 τ1 : ℝ} (h : τ0 < τ1) :
    (seed Pl E a s L τ0 X0 m0).2 < (seed Pl E a s L τ1 X0 m0).2 := by
  rw [seed_fund, seed_fund]
  have := mul_lt_mul_of_pos_right h hR
  linarith

omit [Fintype S] [Fintype J] in
/-- (iv) Buyers' total date-1 savings fall strictly with `τ₀`, one for one with the fund. -/
theorem seed_savings_anti (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) (X0 m0 : J → ℝ)
    (hR : 0 < ∑ i, resources Pl E a s L i) {τ0 τ1 : ℝ} (h : τ0 < τ1) :
    ∑ i, (seed Pl E a s L τ1 X0 m0).1.1 i < ∑ i, (seed Pl E a s L τ0 X0 m0).1.1 i ∧
      ∑ i, (seed Pl E a s L τ0 X0 m0).1.1 i - ∑ i, (seed Pl E a s L τ1 X0 m0).1.1 i
        = (seed Pl E a s L τ1 X0 m0).2 - (seed Pl E a s L τ0 X0 m0).2 := by
  have e : ∀ τ, ∑ i, (seed Pl E a s L τ X0 m0).1.1 i = (1 - τ) * ∑ i, resources Pl E a s L i := by
    intro τ; show ∑ i, (1 - τ) * resources Pl E a s L i = _; rw [← mul_sum]
  rw [e, e, seed_fund, seed_fund]
  have := mul_lt_mul_of_pos_right h hR
  constructor <;> nlinarith

omit [Fintype S] [Fintype J] in
/-- (v) The seed fund reaches a target `T` exactly from the threshold contribution on. -/
theorem least_seed (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 T : ℝ) (X0 m0 : J → ℝ)
    (hR : 0 < ∑ i, resources Pl E a s L i) :
    T ≤ (seed Pl E a s L τ0 X0 m0).2 ↔
      (T - max (Pl.buffer - L) 0) / ∑ i, resources Pl E a s L i ≤ τ0 := by
  rw [seed_fund, div_le_iff₀ hR]
  constructor <;> intro h <;> linarith

omit [Fintype S] [Fintype J] in
/-- (v) The guaranteed floor `min(B₀, T)` is at its maximum `T` exactly from the threshold on, and strictly
below it before; above the threshold a larger `τ₀` changes nothing in the floor and only lowers savings. -/
theorem least_seed_floor (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 T : ℝ) (X0 m0 : J → ℝ)
    (hR : 0 < ∑ i, resources Pl E a s L i) :
    ((T - max (Pl.buffer - L) 0) / ∑ i, resources Pl E a s L i ≤ τ0 →
        min (seed Pl E a s L τ0 X0 m0).2 T = T) ∧
      (τ0 < (T - max (Pl.buffer - L) 0) / ∑ i, resources Pl E a s L i →
        min (seed Pl E a s L τ0 X0 m0).2 T < T) := by
  constructor
  · intro h; exact min_eq_right ((least_seed Pl E a s L τ0 T X0 m0 hR).2 h)
  · intro h
    have : ¬ T ≤ (seed Pl E a s L τ0 X0 m0).2 := fun hT =>
      absurd ((least_seed Pl E a s L τ0 T X0 m0 hR).1 hT) (not_le.2 h)
    exact min_lt_iff.2 (Or.inl (not_le.1 this))

#print axioms RecurrentFloor.seq_floor
#print axioms RecurrentFloor.recurrent_floor
#print axioms RecurrentFloor.recurrent_income_floor
#print axioms RecurrentFloor.seed_fund_mono
#print axioms RecurrentFloor.seed_savings_anti
#print axioms RecurrentFloor.least_seed
#print axioms RecurrentFloor.least_seed_floor

end RecurrentFloor

end
