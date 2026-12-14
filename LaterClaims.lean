import RecurrentFloor
import ForwardFormation

/-! Stage 799 (draft): later-date claims, part 1. The path, boundedness and assembly layer.

797 derived the date-1 claim. A unit also carries every later date's payout from the fund, and pricing that stream
by 795 (iii) needs each date's per-unit payout to be continuous in formation holdings and uniformly bounded. Here the
problem is reduced to ONE remaining input, the continuity of 788's date map in the state (G1–G2 below).

(i)   `gpath_cont`: if the certificate does not depend on the state (it reads only the date's evidence and shock),
      and the date map is continuous on an invariant set `U`, then every date's state is continuous in the initial
      state on `U`. With a state-dependent certificate this can fail: the gate switches discontinuously.
(ii)  `fund_upper`: the next fund (before the tranche dividend) is at most `(1 − (1 − τ) ρ) B + τ Σ Inc`, because
      claims are paid out of the fund and only the share `τ` of what is paid out comes back.
(iii) `div_le`: the tranche dividend is at most `|J| g̅ R̅ K̅` (holdings are capped by capacity).
(iv)  `fund_path_upper`: with bounded incomes, tranche shares, payoffs and capacity, the fund along every gated path
      stays at most `max(B₀, B̅)`, `B̅ = (τ |H| I̅ + |J| g̅ R̅ K̅) / ((1 − τ) ρ)`. Uniform in the date.
(v)   `later_forward`: assume the date map of 788 is continuous on admissible states (G2) and the certificate does
      not depend on the state. Let the formation map send holdings `a` and the formation state `s` continuously to
      an admissible date-1 state (as 791/797 do), with funds at most `B̅₀`. Per unit, date `t` pays
      `d_t(a, s) = ρ B_t / supply`, the pro-rata per-unit share of the fund's payout at any formation outcome (where
      holdings sum to supply). Then a forward-looking formation equilibrium pricing the WHOLE discounted stream
      exists (795 (iii)), provided 795's admissibility condition holds at the explicit bound
      `ρ max(B̅₀, B̅) / (supply (1 − β))`.

Still OPEN (the core, G1–G2): continuity of 788's date map on admissible states. It needs
  G1: continuity in (reserve income, savings) of the REDUCED date equilibrium (weights, state wealths, issue
      volumes), the part 753 (`multi_unique`) proves unique. Route: 651 (`cont_of_unique`) on the open set of
      positive weights and prices, with a closed graph there and a locally compact range bounded away from zero.
  G2: primitives `P X ξ m` and the rules `Inc`, `adm`, `Lam`, `g` continuous in the state, and the menu `Av X`
      locally constant in installed capacity.
Not claimed: anything about state-dependent certificates. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace LaterClaims
open GatedPath

/-! ### (i) Continuity of the gated path in the initial state -/
section Generic
variable {St Ξ Sx : Type*} [TopologicalSpace St] {Step : St → Ξ → Sx → St → Prop}

theorem gpath_cont {c : Ξ → Sx → Prop} {ξ : ℕ → Ξ} {σ : ℕ → Sx} {U : Set St}
    (hU : ∀ p ∈ U, ∀ a b, gnext Step p a b ∈ U)
    (hT : ∀ a b, ContinuousOn (fun p => gnext Step p a b) U) (n : ℕ) :
    ContinuousOn (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ n) U ∧
      ∀ p0 ∈ U, gpath Step (fun _ a b => c a b) p0 ξ σ n ∈ U := by
  induction n with
  | zero => exact ⟨continuousOn_id, fun p0 h => h⟩
  | succ n ih =>
    obtain ⟨hc, hm⟩ := ih
    by_cases h : c (ξ n) (σ n)
    · have e : (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ (n + 1)) =
          fun p0 => gnext Step (gpath Step (fun _ a b => c a b) p0 ξ σ n) (ξ n) (σ n) := by
        funext p0; rw [gpath_succ]; exact ite_eq_left h
      refine ⟨?_, fun p0 hp => ?_⟩
      · rw [e]; exact (hT (ξ n) (σ n)).comp hc (fun p0 hp => hm p0 hp)
      · have h' := congrFun e p0
        simp only at h'
        rw [h']; exact hU _ (hm p0 hp) _ _
    · have e : (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ (n + 1)) =
          fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ n := by
        funext p0; rw [gpath_succ]; exact ite_eq_right h
      refine ⟨?_, fun p0 hp => ?_⟩
      · rw [e]; exact hc
      · have h' := congrFun e p0
        simp only at h'
        rw [h']; exact hm p0 hp

end Generic

open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DividendFloor

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype Sx] [Fintype J] in
/-- (ii) Upper bound on the next fund before the tranche dividend. -/
theorem fund_upper (hr : Ok r) {p : FSt Hh J} (hB : 0 < p.2) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) :
    nB r p ξ s Wv V ≤ (1 - (1 - r.τ) * r.ρ) * p.2 + r.τ * ∑ h, r.Inc p ξ s Wv V h := by
  have e := fund_change (p := p) (ξ := ξ) (s := s) (Wv := Wv) (V := V) hr
  have hc : 0 ≤ ∑ h, cl r p ξ s Wv V h := sum_nonneg fun h _ => cl_nonneg hr hB h
  have h1 : 0 ≤ 1 - r.τ := by linarith [hr.hτ1]
  nlinarith [mul_nonneg h1 hc]

omit [Fintype Sx] in
/-- (iii) The tranche dividend is bounded by capacity. -/
theorem div_le {A : Finset J} {gv : J → ℝ} {R : Sx → A → ℝ} {u : Hh → A → ℝ} {K : A → ℝ} {gb Rb Kb : ℝ}
    (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (_hg0 : ∀ j, 0 ≤ gv j) (hg : ∀ j, gv j ≤ gb)
    (hR0 : ∀ s i, 0 ≤ R s i) (hR : ∀ s i, R s i ≤ Rb) (hu : Feas K u) (hK : ∀ i, K i ≤ Kb) (s : Sx) :
    FundedReturn.div gv R s u ≤ Fintype.card J * (gb * Rb * Kb) := by
  have hc : 0 ≤ gb * Rb * Kb := mul_nonneg (mul_nonneg hgb hRb) hKb
  unfold FundedReturn.div
  calc ∑ i : A, gv (i : J) * R s i * ∑ h, u h i ≤ ∑ _i : A, gb * Rb * Kb := by
        refine sum_le_sum fun i _ => ?_
        have h1 : gv (i : J) * R s i ≤ gb * Rb := mul_le_mul (hg i) (hR s i) (hR0 s i) hgb
        have hs : ∑ h, u h i ≤ Kb := (hu.2 i).trans (hK i)
        exact mul_le_mul h1 hs (sum_nonneg fun h _ => hu.1 h i) (mul_nonneg hgb hRb)
    _ = (A.card : ℝ) * (gb * Rb * Kb) := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ Fintype.card J * (gb * Rb * Kb) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ A) hc

/-- One executed date raises the fund by at most the explicit bound. -/
theorem rstep_fund_le (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    {p p' : FSt Hh J} {ξ : Ξ} {s : Sx} (hp : FOk p) (hs : RStep Av P r g p ξ s p') :
    p'.2 ≤ (1 - (1 - r.τ) * r.ρ) * p.2 + r.τ * (Fintype.card Hh * Ib)
      + Fintype.card J * (gb * Rb * Kb) := by
  obtain ⟨x, hx, rfl⟩ := hs
  dsimp only
  have h1 := fund_upper hr hp.2 ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2)
  have h2 : ∑ h, r.Inc p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2) h
      ≤ Fintype.card Hh * Ib := by
    calc _ ≤ ∑ _h : Hh, Ib := sum_le_sum fun h _ => hInc _ _ _ _ _ h
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 := div_le hgb hRb hKb (hg0 p ξ) (hgu p ξ) (P p.1.2.1 ξ p.1.2.2).hR
    (hRu p.1.2.1 ξ p.1.2.2) hx.2.1 (hKu p.1.2.1 ξ p.1.2.2) s
  have h5 := mul_le_mul_of_nonneg_left h2 hr.hτ0
  linarith

/-- The uniform fund bound. -/
def Bbar (r : Rules Sx J Hh Ξ) (Ib gb Rb Kb : ℝ) : ℝ :=
  (r.τ * (Fintype.card Hh * Ib) + Fintype.card J * (gb * Rb * Kb)) / ((1 - r.τ) * r.ρ)

/-- (iv) The fund stays bounded along every gated path. -/
theorem fund_path_upper [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (n : ℕ) :
    (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2 ≤ max p0.2 (Bbar r Ib gb Rb Kb) := by
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg0 hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  have hq : 0 < (1 - r.τ) * r.ρ := mul_pos (by linarith [hr.hτ1]) hr.hρ0
  have hBM : Bbar r Ib gb Rb Kb ≤ max p0.2 (Bbar r Ib gb Rb Kb) := le_max_right _ _
  have hT : r.τ * (Fintype.card Hh * Ib) + Fintype.card J * (gb * Rb * Kb)
      ≤ (1 - r.τ) * r.ρ * max p0.2 (Bbar r Ib gb Rb Kb) := by
    unfold Bbar at hBM ⊢
    rw [div_le_iff₀ hq] at hBM
    linarith
  have hc : 0 ≤ 1 - (1 - r.τ) * r.ρ := by
    nlinarith [hr.hτ0, hr.hτ1, hr.hρ0, hr.hρ1]
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
    · have h1 := rstep_fund_le P hr hgb hRb hKb hg0 hgu hInc hRu hKu (hok n) hs
      have h4 := mul_le_mul_of_nonneg_left ih hc
      nlinarith
    · rw [he]; exact ih

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation in
/-- (v) Later-date claims priced forward, given continuity of the date map (G1–G2). -/
theorem later_forward [Nonempty Hh] {I S : Type*} [Fintype I] [Fintype S]
    {Pl : Plan} {E : Economy I S} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb B0 β : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (hB0 : 0 ≤ B0)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    (c : Ξ → Sx → Prop)
    (hT : ∀ a b, ContinuousOn (fun p => GatedPath.gnext (RStep Av P r g) p a b) {p | FOk p})
    (φ : (I → ℝ) → S → FSt Hh J) (hφ : ∀ s, Continuous fun a => φ a s) (hφok : ∀ a s, FOk (φ a s))
    (hφB : ∀ a s, (φ a s).2 ≤ B0) (ξ : S → ℕ → Ξ) (σ : S → ℕ → Sx)
    (hA : ForwardFormation.Admits Pl E
      (r.ρ * max B0 (Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))) :
    ∃ V q a, ForwardFormation.Forward Pl E
      (r.ρ * max B0 (Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))
      (ForwardFormation.pv β (fun t a s =>
        r.ρ * (GatedPath.gpath (RStep Av P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t).2
          / supply Pl)) V q a := by
  have hS := FormedCycle.supply_pos Pl
  have hU : ∀ p ∈ {p : FSt Hh J | FOk p}, ∀ a b, GatedPath.gnext (RStep Av P r g) p a b ∈ {p | FOk p} :=
    fun p hp a b => rstep_pos hr hg0 hp (GatedPath.gnext_spec (rstep_exists hAv P hr hp a b))
  refine ForwardFormation.forward_exists_stream hβ0 hβ1
    (div_nonneg (mul_nonneg hr.hρ0.le (le_max_of_le_left hB0)) hS.le) hA (fun t a s => ⟨?_, ?_⟩) (fun t s => ?_)
  · obtain ⟨hok, -, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := fun _ a b => c a b)
      (ξ := ξ s) (σ := σ s) FOk
      (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg0 hp hs)
      (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) (hφok a s)
    exact div_nonneg (mul_nonneg hr.hρ0.le (hok t).2.le) hS.le
  · have h1 := fund_path_upper hAv P hr hgb hRb hKb hg0 hgu hInc hRu hKu (fun _ a b => c a b) (hφok a s)
      (ξ s) (σ s) t
    have h2 : max (φ a s).2 (Bbar r Ib gb Rb Kb) ≤ max B0 (Bbar r Ib gb Rb Kb) :=
      max_le_max (hφB a s) le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) hr.hρ0.le) hS.le
  · have hc := (gpath_cont (ξ := ξ s) (σ := σ s) (c := c) hU hT t).1
    have : Continuous fun a => GatedPath.gpath (RStep Av P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t :=
      hc.comp_continuous (hφ s) (fun a => hφok a s)
    exact ((continuous_const.mul (continuous_snd.comp this)).div_const _)

#print axioms LaterClaims.gpath_cont
#print axioms LaterClaims.fund_upper
#print axioms LaterClaims.div_le
#print axioms LaterClaims.fund_path_upper
#print axioms LaterClaims.later_forward

end LaterClaims

end
