import ReserveNetMaster

/-! Stage 787 (draft): the funded, evidence-gated productive cycle. Reserve income comes from an actual fund.

Stages 751–754b run the productive loop on reserve income `y > 0`, but `y` is a fixed input: nothing in the model
pays for it. Here the reserve is a fund `B` carried in the state, and every flow in and out of it is in the model.

State: savings `S`, installed capacity `X`, learned contract values `m` (754) and the fund balance `B`. One date:
1. the menu, shock and primitives are those of 754/754b (menu from installed capacity, shock `ξ`, contract values);
2. reserve income is paid OUT OF THE FUND: household `h` receives `ω_h · ρ · B` (`ω` = fund shares, `Σ ω = 1`,
   payout rate `ρ ∈ (0, 1)`). The date's market is 749's equilibrium at that income;
3. production and the realised state give each household its net income `Inc ≥ 0` by any rule of 754b (operating
   costs, outside claims, control votes netted under limited liability);
4. admitted protection claims `a_h ≥ 0` (attested and not under open dispute, 413/428) are paid from the fund, pro
   rata if they exceed the cap `κ (1 − ρ) B` (`κ < 1`), so the fund never pays out more than it holds;
5. each household contributes the share `τ ∈ [0, 1)` of its resources (income + reserve income + claims) back to
   the fund (replenishment), saves the share `Λ ∈ (0, 1]` of the rest and consumes what is left;
6. capacity is carried forward with failure write-offs, contract values are learned (754);
7. the transition is executed only when the date's evidence certifies it (`cert`); otherwise the state is held.
   Every executed date is appended to a public log.

(i)   `fstep_exists`, `fstep_pos`, `fstep_unique`: from any admissible state the next state exists, is admissible
      (savings > 0, capacity ≥ 0, contract values > 0, FUND > 0) and is unique, for any number of issues. Nothing
      is assumed about payoffs: every project may pay zero (joint failure).
(ii)  `funded_accounts`: nothing is created. Savings + consumption + next fund = net income + fund. Reserve income
      and claims are paid out of the fund's own balance.
(iii) `fund_lower`, `fund_change`, `fund_grows_iff`: the fund keeps at least the share `(1 − ρ)(1 − κ)` of its
      balance whatever happens; it does not fall exactly when contributions cover payouts,
      `(1 − τ)(ρ B + claims) ≤ τ · income`.
(iv)  `claims_capped`, `paid_le_admitted`, `paid_attested`: claims paid are nonnegative, at most admitted, in total
      at most the cap, and a claim is paid only if it was attested (provenance).
(v)   `gpath_exists_unique`: with evidence gating, exactly one path for every sequence of shocks and states, every
      state admissible. `reserve_income_lower`: at every date every household's reserve income is at least
      `ω_h ρ ((1 − ρ)(1 − κ))ᵗ B₀ > 0`. This is derived, not assumed.
(vi)  `executed_certified`, `logs_certified`, `logs_prefix`, `replay`: every executed date was certified; the log
      only grows; an auditor holding only the initial state and the log recomputes the current state exactly.

Not claimed: the fund holds its balance as interest-free cash. It does not invest in the projects, so reserve income
is a drawdown of real capital replenished by contributions, not a return on it. That the evidence and attestations
are true in the world (532). Optimality of the contribution, payout and saving rates (they are rules, possibly voted,
751/759). A long-run fund level. Under repeated joint failure the fund shrinks geometrically: it stays positive, but
does not stay large. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace FundedCycle
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- State: 754's state (savings, installed capacity, contract values) and the fund balance. -/
abbrev FSt (Hh J : Type*) := RSt Hh J × ℝ

/-- Admissible states: 754's conditions and a positive fund. -/
def FOk (p : FSt Hh J) : Prop := ROk p.1 ∧ 0 < p.2

/-- The institutional rules of the cycle. -/
structure Rules (Sx J Hh Ξ : Type*) where
  /-- fund payout rate -/
  ρ : ℝ
  /-- claims cap, as a share of the fund after payout -/
  κ : ℝ
  /-- contribution rate -/
  τ : ℝ
  /-- fund shares -/
  ω : Hh → ℝ
  /-- saving (retention) rule, possibly voted -/
  Lam : FSt Hh J → Ξ → Sx → ℝ
  /-- net income rule (754b) -/
  Inc : FSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ
  /-- admitted claims (attested, not under open dispute) -/
  adm : FSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ
  /-- failure -/
  F : Sx → J → Prop
  /-- depreciation -/
  dS : Sx → J → ℝ
  /-- learning rates -/
  lr : J → ℝ

/-- Conditions on the rules. -/
structure Ok (r : Rules Sx J Hh Ξ) : Prop where
  hρ0 : 0 < r.ρ
  hρ1 : r.ρ < 1
  hκ0 : 0 ≤ r.κ
  hκ1 : r.κ < 1
  hτ0 : 0 ≤ r.τ
  hτ1 : r.τ < 1
  hω : ∀ h, 0 < r.ω h
  hω1 : ∑ h, r.ω h = 1
  hL0 : ∀ p ξ s, 0 < r.Lam p ξ s
  hL1 : ∀ p ξ s, r.Lam p ξ s ≤ 1
  hI : ∀ p ξ s Wv V h, 0 ≤ r.Inc p ξ s Wv V h
  hA : ∀ p ξ s Wv V h, 0 ≤ r.adm p ξ s Wv V h
  hd1 : ∀ s j, r.dS s j ≤ 1
  hr0 : ∀ j, 0 ≤ r.lr j
  hr1 : ∀ j, r.lr j < 1

/-- Reserve income, paid out of the fund. -/
def yF (r : Rules Sx J Hh Ξ) (B : ℝ) (h : Hh) : ℝ := r.ω h * (r.ρ * B)

/-- The claims cap. -/
def cap (r : Rules Sx J Hh Ξ) (B : ℝ) : ℝ := r.κ * ((1 - r.ρ) * B)

/-- Pro-rata payment of claims `a` from a cap `c`. -/
def pay (a : Hh → ℝ) (c : ℝ) (h : Hh) : ℝ := a h * min 1 (c / ∑ k, a k)

/-- Claims paid. -/
def cl (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) : Hh → ℝ :=
  pay (r.adm p ξ s Wv V) (cap r p.2)

/-- A household's resources: net income, reserve income, claims paid. -/
def res (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) (h : Hh) : ℝ :=
  r.Inc p ξ s Wv V h + yF r p.2 h + cl r p ξ s Wv V h

/-- Next savings. -/
def nS (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) (h : Hh) : ℝ :=
  r.Lam p ξ s * ((1 - r.τ) * res r p ξ s Wv V h)

/-- Consumption. -/
def cons (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) (h : Hh) : ℝ :=
  (1 - r.Lam p ξ s) * ((1 - r.τ) * res r p ξ s Wv V h)

/-- Next fund balance: what is left after payout and claims, plus contributions. -/
def nB (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) : ℝ :=
  (1 - r.ρ) * p.2 - ∑ h, cl r p ξ s Wv V h + r.τ * ∑ h, res r p ξ s Wv V h

/-- One date of the funded cycle. -/
def FStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (p' : FSt Hh J) : Prop :=
  ∃ x : (Hh → ℝ) × (Av p.1.2.1 → ℝ) × (Hh → Av p.1.2.1 → ℝ),
    IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
      (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x ∧
    p' = ((nS r p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2),
           carry r.F r.dS s (fun i => ∑ h, x.2.2 h i),
           fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (P p.1.2.1 ξ p.1.2.2).R p.1.2.2 s) j),
          nB r p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2))

variable {r : Rules Sx J Hh Ξ}

omit [Fintype Sx] [Fintype J] in
theorem yF_pos (hr : Ok r) {B : ℝ} (hB : 0 < B) : ∀ h, 0 < yF r B h :=
  fun h => mul_pos (hr.hω h) (mul_pos hr.hρ0 hB)

omit [Fintype Sx] [Fintype J] in
theorem cap_nonneg (hr : Ok r) {B : ℝ} (hB : 0 < B) : 0 ≤ cap r B :=
  mul_nonneg hr.hκ0 (mul_nonneg (by linarith [hr.hρ1]) hB.le)

theorem pay_nonneg {a : Hh → ℝ} (ha : ∀ h, 0 ≤ a h) {c : ℝ} (hc : 0 ≤ c) (h : Hh) : 0 ≤ pay a c h :=
  mul_nonneg (ha h) (le_min zero_le_one (div_nonneg hc (sum_nonneg fun k _ => ha k)))

/-- (iv) A claim is paid at most its admitted amount. -/
theorem paid_le_admitted {a : Hh → ℝ} (ha : ∀ h, 0 ≤ a h) (c : ℝ) (h : Hh) : pay a c h ≤ a h := by
  unfold pay; exact mul_le_of_le_one_right (ha h) (min_le_left _ _)

/-- (iv) Claims paid in total never exceed the cap. -/
theorem claims_capped {a : Hh → ℝ} (ha : ∀ h, 0 ≤ a h) {c : ℝ} (hc : 0 ≤ c) : ∑ h, pay a c h ≤ c := by
  unfold pay
  rw [← sum_mul]
  rcases (sum_nonneg fun k _ => ha k : (0 : ℝ) ≤ ∑ k, a k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hc
  · calc (∑ k, a k) * min 1 (c / ∑ k, a k) ≤ (∑ k, a k) * (c / ∑ k, a k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h0.le
      _ = c := by field_simp

theorem pay_ne {a : Hh → ℝ} {c : ℝ} {h : Hh} (h0 : 0 < pay a c h) : a h ≠ 0 := by
  intro e; unfold pay at h0; rw [e, zero_mul] at h0; exact lt_irrefl _ h0

/-- (iv) Provenance: when admitted claims are the attested losses, a paid claim was attested. -/
theorem paid_attested {att : Hh → Prop} {L : Hh → ℝ} {c : ℝ} {h : Hh}
    (h0 : 0 < pay (fun k => if att k then L k else 0) c h) : att h := by
  by_contra hn
  exact pay_ne h0 (by simp [hn])

variable {p : FSt Hh J} {ξ : Ξ} {s : Sx} {Wv : Hh → ℝ} {V : J → ℝ}

omit [Fintype Sx] [Fintype J] in
theorem cl_nonneg (hr : Ok r) (hB : 0 < p.2) (h : Hh) : 0 ≤ cl r p ξ s Wv V h :=
  pay_nonneg (hr.hA p ξ s Wv V) (cap_nonneg hr hB) h

omit [Fintype Sx] [Fintype J] in
theorem cl_sum (hr : Ok r) (hB : 0 < p.2) : ∑ h, cl r p ξ s Wv V h ≤ cap r p.2 :=
  claims_capped (hr.hA p ξ s Wv V) (cap_nonneg hr hB)

omit [Fintype Sx] [Fintype J] in
theorem res_pos (hr : Ok r) (hB : 0 < p.2) (h : Hh) : 0 < res r p ξ s Wv V h := by
  unfold res
  have := hr.hI p ξ s Wv V h
  have := yF_pos hr hB h
  have := cl_nonneg (ξ := ξ) (s := s) (Wv := Wv) (V := V) hr hB h
  linarith

omit [Fintype Sx] [Fintype J] in
theorem nS_pos (hr : Ok r) (hB : 0 < p.2) (h : Hh) : 0 < nS r p ξ s Wv V h :=
  mul_pos (hr.hL0 p ξ s) (mul_pos (by linarith [hr.hτ1]) (res_pos hr hB h))

omit [Fintype Sx] [Fintype J] in
theorem cons_nonneg (hr : Ok r) (hB : 0 < p.2) (h : Hh) : 0 ≤ cons r p ξ s Wv V h :=
  mul_nonneg (by linarith [hr.hL1 p ξ s]) (mul_nonneg (by linarith [hr.hτ1]) (res_pos hr hB h).le)

omit [Fintype Sx] [Fintype J] in
/-- (iii) The fund keeps at least the share `(1 − ρ)(1 − κ)` of its balance. -/
theorem fund_lower (hr : Ok r) (hB : 0 < p.2) :
    (1 - r.ρ) * (1 - r.κ) * p.2 ≤ nB r p ξ s Wv V := by
  unfold nB
  have h1 := cl_sum (ξ := ξ) (s := s) (Wv := Wv) (V := V) hr hB
  have h2 : 0 ≤ ∑ h, res r p ξ s Wv V h := sum_nonneg fun h _ => (res_pos hr hB h).le
  have h3 := mul_nonneg hr.hτ0 h2
  unfold cap at h1
  have e : (1 - r.ρ) * (1 - r.κ) * p.2 = (1 - r.ρ) * p.2 - r.κ * ((1 - r.ρ) * p.2) := by ring
  rw [e]; linarith

omit [Fintype Sx] [Fintype J] in
theorem factor_pos (hr : Ok r) : 0 < (1 - r.ρ) * (1 - r.κ) :=
  mul_pos (by linarith [hr.hρ1]) (by linarith [hr.hκ1])

omit [Fintype Sx] [Fintype J] in
theorem factor_le (hr : Ok r) : (1 - r.ρ) * (1 - r.κ) ≤ 1 := by
  have h1 : 0 ≤ 1 - r.κ := by linarith [hr.hκ1]
  have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
  have h3 : 1 - r.ρ ≤ 1 := by linarith [hr.hρ0]
  nlinarith [mul_le_mul h3 h2 h1 zero_le_one]

omit [Fintype Sx] [Fintype J] in
theorem nB_pos (hr : Ok r) (hB : 0 < p.2) : 0 < nB r p ξ s Wv V :=
  lt_of_lt_of_le (mul_pos (factor_pos hr) hB) (fund_lower hr hB)

omit [Fintype Sx] [Fintype J] in
theorem sum_res (hr : Ok r) :
    ∑ h, res r p ξ s Wv V h = ∑ h, r.Inc p ξ s Wv V h + r.ρ * p.2 + ∑ h, cl r p ξ s Wv V h := by
  unfold res yF
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hr.hω1, one_mul]

omit [Fintype Sx] [Fintype J] in
/-- (ii) Nothing is created: savings + consumption + next fund = net income + fund. -/
theorem funded_accounts (hr : Ok r) :
    ∑ h, nS r p ξ s Wv V h + ∑ h, cons r p ξ s Wv V h + nB r p ξ s Wv V
      = ∑ h, r.Inc p ξ s Wv V h + p.2 := by
  have e : ∑ h, nS r p ξ s Wv V h + ∑ h, cons r p ξ s Wv V h = (1 - r.τ) * ∑ h, res r p ξ s Wv V h := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun h _ => by unfold nS cons; ring
  rw [e]; unfold nB; rw [sum_res hr]; ring

omit [Fintype Sx] [Fintype J] in
/-- (iii) The fund's change: contributions minus payout and claims. -/
theorem fund_change (hr : Ok r) :
    nB r p ξ s Wv V - p.2
      = r.τ * ∑ h, r.Inc p ξ s Wv V h - (1 - r.τ) * (r.ρ * p.2 + ∑ h, cl r p ξ s Wv V h) := by
  unfold nB; rw [sum_res hr]; ring

omit [Fintype Sx] [Fintype J] in
/-- (iii) The fund does not fall exactly when contributions cover payout and claims. -/
theorem fund_grows_iff (hr : Ok r) :
    p.2 ≤ nB r p ξ s Wv V ↔
      (1 - r.τ) * (r.ρ * p.2 + ∑ h, cl r p ξ s Wv V h) ≤ r.τ * ∑ h, r.Inc p ξ s Wv V h := by
  have := fund_change (ξ := ξ) (s := s) (Wv := Wv) (V := V) (p := p) hr
  constructor <;> intro h <;> linarith

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem fstep_exists [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hp : FOk p) (ξ : Ξ) (s : Sx) :
    ∃ p', FStep Av P r p ξ s p' := by
  have : Nonempty (Av p.1.2.1) := (hAv p.1.2.1).to_subtype
  set Q := P p.1.2.1 ξ p.1.2.2
  obtain ⟨w, q, u, hw⟩ :=
    NegishiHetero.a3_hetero (c := Q.c) Q.hθ Q.hK Q.hπ Q.hπ1 Q.hR Q.hpay (yF_pos hr hp.2) hp.1.1
  exact ⟨_, (w, q, u), hw, rfl⟩

omit [Fintype J] in
/-- (i) Admissibility, including a positive fund, is preserved, whatever the projects pay. -/
theorem fstep_pos {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) {p' : FSt Hh J}
    (hp : FOk p) (hs : FStep Av P r p ξ s p') : FOk p' := by
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨-, ⟨hu, -⟩, -⟩ := hx
  have hm0 := hp.1.2.2
  refine ⟨⟨fun h => nS_pos hr hp.2 h, fun j => ?_, fun j => ?_⟩, nB_pos hr hp.2⟩
  · show 0 ≤ carry r.F r.dS s (fun i => ∑ h, x.2.2 h i) j
    unfold carry
    split_ifs with hj
    · exact mul_nonneg (by linarith [FailureLoop.Dd_le (F := r.F) hr.hd1 s j]) (sum_nonneg fun h _ => hu h _)
    · exact le_rfl
  · show 0 < EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (P p.1.2.1 ξ p.1.2.2).R p.1.2.2 s) j
    unfold EffortLearning.upd
    have h3 := MasterLoop.obs_nonneg (P p.1.2.1 ξ p.1.2.2).hR hm0 s j
    have h4 := mul_pos (sub_pos.2 (hr.hr1 j)) (hm0 j)
    have h5 := mul_nonneg (hr.hr0 j) h3
    linarith

omit [Fintype J] in
/-- (i) The next state is unique, for any number of issues. -/
theorem fstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) (hp : FOk p)
    {p1 p2 : FSt Hh J} (h1 : FStep Av P r p ξ s p1) (h2 : FStep Av P r p ξ s p2) : p1 = p2 := by
  obtain ⟨x1, e1, rfl⟩ := h1
  obtain ⟨x2, e2, rfl⟩ := h2
  set Q := P p.1.2.1 ξ p.1.2.2
  have m := MultiIssueUnique.multi_unique Q.hθ Q.hπ Q.hR (yF_pos hr hp.2) hp.1.1 e1 e2
  have hW : (fun k => W Q.R (x1.2.2 k) s) = fun k => W Q.R (x2.2.2 k) s :=
    funext fun k => by rw [m.1 k]
  have hV : vol x1.2.2 = vol x2.2.2 := funext fun j => by
    unfold vol; split_ifs with hj
    · exact m.2.2.2 ⟨j, hj⟩
    · rfl
  have hC : (fun i => ∑ h, x1.2.2 h i) = fun i => ∑ h, x2.2.2 h i := funext fun i => m.2.2.2 i
  rw [hW, hV, hC]

omit [Fintype J] in
/-- One date's fund keeps the share `(1 − ρ)(1 − κ)`. -/
theorem fstep_fund {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) (hp : FOk p)
    {p' : FSt Hh J} (hs : FStep Av P r p ξ s p') : (1 - r.ρ) * (1 - r.κ) * p.2 ≤ p'.2 := by
  obtain ⟨x, -, rfl⟩ := hs
  exact fund_lower hr hp.2

omit [Fintype J] in
/-- (ii) One date's accounts: the realised flows exist and nothing is created. -/
theorem fstep_accounts {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) (hp : FOk p)
    {p' : FSt Hh J} (hs : FStep Av P r p ξ s p') :
    ∃ (Wv : Hh → ℝ) (V : J → ℝ), p'.1.1 = nS r p ξ s Wv V ∧ p'.2 = nB r p ξ s Wv V ∧
      ∑ h, p'.1.1 h + ∑ h, cons r p ξ s Wv V h + p'.2 = ∑ h, r.Inc p ξ s Wv V h + p.2 ∧
      ∑ h, cl r p ξ s Wv V h ≤ cap r p.2 ∧ (∀ h, 0 ≤ cons r p ξ s Wv V h) := by
  obtain ⟨x, -, rfl⟩ := hs
  exact ⟨_, _, rfl, rfl, funded_accounts hr, cl_sum hr hp.2, cons_nonneg hr hp.2⟩

/-! ### Evidence gating, the public log and replay -/

/-- A gated date: executed when certified, otherwise held. -/
def GStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (cert : FSt Hh J → Ξ → Sx → Prop) (p : FSt Hh J) (ξ : Ξ) (s : Sx)
    (p' : FSt Hh J) : Prop :=
  (cert p ξ s ∧ FStep Av P r p ξ s p') ∨ (¬ cert p ξ s ∧ p' = p)

/-- The (ungated) transition as a function; the auditor's replay map. -/
def nxt (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) : FSt Hh J :=
  if h : ∃ p', FStep Av P r p ξ s p' then Classical.choose h else p

/-- The gated path. -/
def path (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ℕ → FSt Hh J
  | 0 => p0
  | n + 1 => if cert (path Av P r cert p0 ξ σ n) (ξ n) (σ n)
      then nxt Av P r (path Av P r cert p0 ξ σ n) (ξ n) (σ n) else path Av P r cert p0 ξ σ n

/-- The public log of executed dates. -/
def logs (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ℕ → List (Ξ × Sx)
  | 0 => []
  | n + 1 => if cert (path Av P r cert p0 ξ σ n) (ξ n) (σ n)
      then logs Av P r cert p0 ξ σ n ++ [(ξ n, σ n)] else logs Av P r cert p0 ξ σ n

omit [Fintype J] in
theorem nxt_spec [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hp : FOk p) :
    FStep Av P r p ξ s (nxt Av P r p ξ s) := by
  have hex := fstep_exists hAv P hr hp ξ s
  unfold nxt; rw [dite_eq_left hex]; exact Classical.choose_spec hex

omit [Fintype J] in
theorem gstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r)
    {cert : FSt Hh J → Ξ → Sx → Prop} (hp : FOk p) {p1 p2 : FSt Hh J}
    (h1 : GStep Av P r cert p ξ s p1) (h2 : GStep Av P r cert p ξ s p2) : p1 = p2 := by
  rcases h1 with ⟨c1, s1⟩ | ⟨c1, s1⟩ <;> rcases h2 with ⟨c2, s2⟩ | ⟨c2, s2⟩
  · exact fstep_unique hr hp s1 s2
  · exact absurd c1 c2
  · exact absurd c2 c1
  · rw [s1, s2]

omit [Fintype J] in
/-- (v) Exactly one gated path; every state admissible. -/
theorem gpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (cert : FSt Hh J → Ξ → Sx → Prop)
    {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, FOk (path Av P r cert p0 ξ σ t)) ∧
    (∀ t, GStep Av P r cert (path Av P r cert p0 ξ σ t) (ξ t) (σ t) (path Av P r cert p0 ξ σ (t + 1))) ∧
    ∀ Qa : ℕ → FSt Hh J, Qa 0 = p0 → (∀ t, GStep Av P r cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = path Av P r cert p0 ξ σ := by
  have hok : ∀ t, FOk (path Av P r cert p0 ξ σ t) ∧
      GStep Av P r cert (path Av P r cert p0 ξ σ t) (ξ t) (σ t) (path Av P r cert p0 ξ σ (t + 1)) := by
    intro t
    induction t with
    | zero =>
        refine ⟨hp0, ?_⟩
        by_cases hc : cert p0 (ξ 0) (σ 0)
        · left; refine ⟨hc, ?_⟩
          show FStep Av P r p0 (ξ 0) (σ 0) (if cert p0 (ξ 0) (σ 0) then nxt Av P r p0 (ξ 0) (σ 0) else p0)
          rw [ite_eq_left hc]; exact nxt_spec hAv P hr hp0
        · right; refine ⟨hc, ?_⟩
          show (if cert p0 (ξ 0) (σ 0) then nxt Av P r p0 (ξ 0) (σ 0) else p0) = p0
          rw [ite_eq_right hc]
    | succ n ih =>
        have hn : FOk (path Av P r cert p0 ξ σ (n + 1)) := by
          rcases ih.2 with ⟨-, hs⟩ | ⟨-, he⟩
          · exact fstep_pos hr ih.1 hs
          · rw [he]; exact ih.1
        refine ⟨hn, ?_⟩
        set q := path Av P r cert p0 ξ σ (n + 1) with hq
        by_cases hc : cert q (ξ (n + 1)) (σ (n + 1))
        · left; refine ⟨hc, ?_⟩
          show FStep Av P r q (ξ (n + 1)) (σ (n + 1))
            (if cert q (ξ (n + 1)) (σ (n + 1)) then nxt Av P r q (ξ (n + 1)) (σ (n + 1)) else q)
          rw [ite_eq_left hc]; exact nxt_spec hAv P hr hn
        · right; refine ⟨hc, ?_⟩
          show (if cert q (ξ (n + 1)) (σ (n + 1)) then nxt Av P r q (ξ (n + 1)) (σ (n + 1)) else q) = q
          rw [ite_eq_right hc]
  refine ⟨fun t => (hok t).1, fun t => (hok t).2, fun Qa h0 hQ => ?_⟩
  funext t
  induction t with
  | zero => exact h0
  | succ n ih =>
      have h1 := hQ n
      rw [ih] at h1
      exact gstep_unique hr (hok n).1 h1 (hok n).2

omit [Fintype J] in
/-- (v) The fund stays above a positive geometric floor at every date. -/
theorem fund_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (cert : FSt Hh J → Ξ → Sx → Prop)
    {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) :
    ((1 - r.ρ) * (1 - r.κ)) ^ t * p0.2 ≤ (path Av P r cert p0 ξ σ t).2 := by
  obtain ⟨hok, hst, -⟩ := gpath_exists_unique hAv P hr cert hp0 ξ σ
  induction t with
  | zero => show ((1 - r.ρ) * (1 - r.κ)) ^ 0 * p0.2 ≤ p0.2; rw [pow_zero, one_mul]
  | succ n ih =>
      have hc0 := factor_pos hr
      have hc1 := factor_le hr
      have hfl : 0 ≤ ((1 - r.ρ) * (1 - r.κ)) ^ n * p0.2 := mul_nonneg (pow_nonneg hc0.le n) hp0.2.le
      rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
      · have := fstep_fund hr (hok n) hs
        calc ((1 - r.ρ) * (1 - r.κ)) ^ (n + 1) * p0.2
            = (1 - r.ρ) * (1 - r.κ) * (((1 - r.ρ) * (1 - r.κ)) ^ n * p0.2) := by ring
          _ ≤ (1 - r.ρ) * (1 - r.κ) * (path Av P r cert p0 ξ σ n).2 :=
              mul_le_mul_of_nonneg_left ih hc0.le
          _ ≤ _ := this
      · rw [he]
        calc ((1 - r.ρ) * (1 - r.κ)) ^ (n + 1) * p0.2
            = (1 - r.ρ) * (1 - r.κ) * (((1 - r.ρ) * (1 - r.κ)) ^ n * p0.2) := by ring
          _ ≤ 1 * (((1 - r.ρ) * (1 - r.κ)) ^ n * p0.2) := mul_le_mul_of_nonneg_right hc1 hfl
          _ ≤ _ := by rw [one_mul]; exact ih

omit [Fintype J] in
/-- (v) Reserve income is positive at every date, with an explicit floor: derived, not assumed. -/
theorem reserve_income_lower [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (cert : FSt Hh J → Ξ → Sx → Prop)
    {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) (h : Hh) :
    0 < r.ω h * (r.ρ * (((1 - r.ρ) * (1 - r.κ)) ^ t * p0.2)) ∧
      r.ω h * (r.ρ * (((1 - r.ρ) * (1 - r.κ)) ^ t * p0.2)) ≤ yF r (path Av P r cert p0 ξ σ t).2 h := by
  have hc0 := factor_pos hr
  refine ⟨mul_pos (hr.hω h) (mul_pos hr.hρ0 (mul_pos (pow_pos hc0 t) hp0.2)), ?_⟩
  unfold yF
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fund_floor hAv P hr cert hp0 ξ σ t) hr.hρ0.le) (hr.hω h).le

omit [Fintype J] in
/-- (vi) Every executed date was certified. -/
theorem executed_certified (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (n : ℕ)
    (hne : path Av P r cert p0 ξ σ (n + 1) ≠ path Av P r cert p0 ξ σ n) :
    cert (path Av P r cert p0 ξ σ n) (ξ n) (σ n) := by
  by_contra hc
  apply hne
  show (if cert (path Av P r cert p0 ξ σ n) (ξ n) (σ n)
      then nxt Av P r (path Av P r cert p0 ξ σ n) (ξ n) (σ n) else path Av P r cert p0 ξ σ n) = _
  rw [ite_eq_right hc]

omit [Fintype J] in
/-- (vi) Every entry of the log is a certified date. -/
theorem logs_certified (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) :
    ∀ e ∈ logs Av P r cert p0 ξ σ t, ∃ i < t, cert (path Av P r cert p0 ξ σ i) (ξ i) (σ i) ∧ e = (ξ i, σ i) := by
  induction t with
  | zero => intro e he; simp [logs] at he
  | succ n ih =>
      intro e he
      simp only [logs] at he
      split_ifs at he with hc
      · rcases List.mem_append.1 he with h1 | h1
        · obtain ⟨i, hi, hci, rfl⟩ := ih e h1
          exact ⟨i, by omega, hci, rfl⟩
        · rw [List.mem_singleton] at h1
          exact ⟨n, by omega, hc, h1⟩
      · obtain ⟨i, hi, hci, rfl⟩ := ih e he
        exact ⟨i, by omega, hci, rfl⟩

omit [Fintype J] in
/-- (vi) The log only grows: the record at `t` is a prefix of the record at every later date. -/
theorem logs_prefix (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t k : ℕ) :
    logs Av P r cert p0 ξ σ t <+: logs Av P r cert p0 ξ σ (t + k) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
      refine ih.trans ?_
      show logs Av P r cert p0 ξ σ (t + k) <+: logs Av P r cert p0 ξ σ (t + k + 1)
      simp only [logs]
      split_ifs
      · exact List.prefix_append _ _
      · exact List.prefix_refl _

omit [Fintype J] in
/-- (vi) Replay: the initial state and the log determine the current state exactly. -/
theorem replay (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (cert : FSt Hh J → Ξ → Sx → Prop) (p0 : FSt Hh J) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) :
    path Av P r cert p0 ξ σ t = (logs Av P r cert p0 ξ σ t).foldl (fun q e => nxt Av P r q e.1 e.2) p0 := by
  induction t with
  | zero => rfl
  | succ n ih =>
      simp only [path, logs]
      split_ifs
      · rw [List.foldl_append, ← ih]; rfl
      · exact ih

#print axioms FundedCycle.claims_capped
#print axioms FundedCycle.paid_le_admitted
#print axioms FundedCycle.paid_attested
#print axioms FundedCycle.fund_lower
#print axioms FundedCycle.funded_accounts
#print axioms FundedCycle.fund_change
#print axioms FundedCycle.fund_grows_iff
#print axioms FundedCycle.fstep_exists
#print axioms FundedCycle.fstep_pos
#print axioms FundedCycle.fstep_unique
#print axioms FundedCycle.fstep_accounts
#print axioms FundedCycle.gpath_exists_unique
#print axioms FundedCycle.fund_floor
#print axioms FundedCycle.reserve_income_lower
#print axioms FundedCycle.executed_certified
#print axioms FundedCycle.logs_certified
#print axioms FundedCycle.logs_prefix
#print axioms FundedCycle.replay

end FundedCycle

end
