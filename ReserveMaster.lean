import MultiIssueUnique
import MasterLoop

/-! Stage 754 (draft): the master loop with reserve income instead of a storage asset (703/751 merge; T2 of
CLOSE_PLAN_2).

State: savings `S > 0`, aggregate installed capacity `X ≥ 0` and learned contract values `m > 0`. At each date:
1. the menu `Av X` depends on installed capacity (682);
2. a shock `ξ` and the contract values `m` select the date's primitives on that menu, `P X ξ m`: beliefs, net
   payoffs (operating costs and outside claims are netted inside, so payoffs are `≥ 0`, 690/699/700), supply
   parameters;
3. the market is an A3 equilibrium with reserve income `y > 0` (749 `IsEq`), so no storage asset and no covering
   condition are needed: every project may pay zero in the same state;
4. capacity carried forward: the volume of each issue, minus the written-off fraction `Dd F dS` (failure writes off
   everything, 683; otherwise depreciation); issues off the menu carry nothing;
5. savings: `S' = β (W + y)` (751);
6. contract values are learned from realised unit payoffs (681, `EffortLearning.upd` with `MasterLoop.obs`).
(i)   `rstep_exists`, `rstep_pos`: a next state exists and is admissible (needs a nonempty menu).
(ii)  `rstep_unique`: the next state is unique, for any number of issues, by 753 (state wealth and volumes are
      unique even when individual holdings are not).
(iii) `rpath_exists_unique`: exactly one path of savings, capacity and contract values for every sequence of
      shocks and states.
So 703's "storage is necessary" holds only without reserve income (698); with a reserve, the loop runs without it.
Not claimed: individual installed holdings (not unique with redundant issues, 666; only aggregates are carried);
voted retention and net-income votes of 711 (the retention rate here is the exogenous `β`; see 711/712 for votes);
the savings rule from an intertemporal problem (T8a).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace ReserveMaster
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The date's primitives on a menu `A`. -/
structure RSetup (Sx A Hh : Type*) [Fintype Sx] [Fintype A] [Fintype Hh] where
  θ : A → ℝ
  K : A → ℝ
  c : A → ℝ
  π : Hh → Sx → ℝ
  R : Sx → A → ℝ
  hθ : ∀ j, 0 < θ j
  hK : ∀ j, 0 < K j
  hπ : ∀ h s, 0 < π h s
  hπ1 : ∀ h, ∑ s, π h s = 1
  hR : ∀ s j, 0 ≤ R s j
  hpay : ∀ j, ∃ s, 0 < R s j

/-- State: savings, aggregate installed capacity, contract values. -/
abbrev RSt (Hh J : Type*) := (Hh → ℝ) × (J → ℝ) × (J → ℝ)

/-- Capacity carried forward from the date's volumes. -/
def carry {A : Finset J} (F : Sx → J → Prop) (dS : Sx → J → ℝ) (s : Sx) (v : A → ℝ) (j : J) : ℝ :=
  if hj : j ∈ A then (1 - FailureLoop.Dd F dS s j) * v ⟨j, hj⟩ else 0

/-- One date of the reserve master loop. -/
def RStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (y : Hh → ℝ) (β : ℝ) (F : Sx → J → Prop) (dS : Sx → J → ℝ) (lr : J → ℝ)
    (p : RSt Hh J) (ξ : Ξ) (s : Sx) (p' : RSt Hh J) : Prop :=
  ∃ x : (Hh → ℝ) × (Av p.2.1 → ℝ) × (Hh → Av p.2.1 → ℝ),
    IsEq (P p.2.1 ξ p.2.2).θ (P p.2.1 ξ p.2.2).K (P p.2.1 ξ p.2.2).c (P p.2.1 ξ p.2.2).π
      (P p.2.1 ξ p.2.2).R y p.1 x ∧
    (∀ h, p'.1 h = β * (W (P p.2.1 ξ p.2.2).R (x.2.2 h) s + y h)) ∧
    p'.2.1 = carry F dS s (fun i => ∑ h, x.2.2 h i) ∧
    p'.2.2 = fun j => EffortLearning.upd lr p.2.2 (MasterLoop.obs (P p.2.1 ξ p.2.2).R p.2.2 s) j

/-- Admissible states. -/
def ROk (p : RSt Hh J) : Prop := (∀ h, 0 < p.1 h) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ ∀ j, 0 < p.2.2 j

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem rstep_exists [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) {y : Hh → ℝ} (hy : ∀ h, 0 < y h) (β : ℝ)
    (F : Sx → J → Prop) (dS : Sx → J → ℝ) (lr : J → ℝ) {p : RSt Hh J} (hS : ∀ h, 0 < p.1 h) (ξ : Ξ) (s : Sx) :
    ∃ p', RStep Av P y β F dS lr p ξ s p' := by
  have : Nonempty (Av p.2.1) := (hAv p.2.1).to_subtype
  set Q := P p.2.1 ξ p.2.2
  obtain ⟨w, q, u, hw⟩ := NegishiHetero.a3_hetero (c := Q.c) Q.hθ Q.hK Q.hπ Q.hπ1 Q.hR Q.hpay hy hS
  exact ⟨(fun h => β * (W Q.R (u h) s + y h), carry F dS s (fun i => ∑ h, u h i),
    fun j => EffortLearning.upd lr p.2.2 (MasterLoop.obs Q.R p.2.2 s) j), (w, q, u), hw, fun h => rfl, rfl, rfl⟩

omit [Fintype J] in
/-- (i) Admissibility is preserved. -/
theorem rstep_pos {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (hβ : 0 < β) {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p p' : RSt Hh J} {ξ : Ξ} {s : Sx}
    (hp : ROk p) (hs : RStep Av P y β F dS lr p ξ s p') : ROk p' := by
  obtain ⟨x, hx, hS', hX', hm'⟩ := hs
  obtain ⟨-, ⟨hu, -⟩, -⟩ := hx
  obtain ⟨-, -, hm0⟩ := hp
  refine ⟨fun h => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hS' h]
    have := MultiIssueUnique.W_nonneg (P p.2.1 ξ p.2.2).hR (hu h) s
    exact mul_pos hβ (by linarith [hy h])
  · rw [hX']; unfold carry
    split_ifs with hj
    · exact mul_nonneg (by linarith [FailureLoop.Dd_le (F := F) hd1 s j]) (sum_nonneg fun h _ => hu h _)
    · exact le_rfl
  · rw [hm']; unfold EffortLearning.upd
    have h3 := MasterLoop.obs_nonneg (P p.2.1 ξ p.2.2).hR hm0 s j
    have h4 := mul_pos (sub_pos.2 (hr1 j)) (hm0 j)
    have h5 := mul_nonneg (hr0 j) h3
    linarith

omit [Fintype J] in
/-- (ii) The next state is unique, for any number of issues. -/
theorem rstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} {F : Sx → J → Prop} {dS : Sx → J → ℝ} {lr : J → ℝ} {p : RSt Hh J} (hS : ∀ h, 0 < p.1 h)
    {ξ : Ξ} {s : Sx} {p1 p2 : RSt Hh J} (h1 : RStep Av P y β F dS lr p ξ s p1)
    (h2 : RStep Av P y β F dS lr p ξ s p2) : p1 = p2 := by
  obtain ⟨x1, e1, s1, c1, l1⟩ := h1
  obtain ⟨x2, e2, s2, c2, l2⟩ := h2
  set Q := P p.2.1 ξ p.2.2
  have m := MultiIssueUnique.multi_unique Q.hθ Q.hπ Q.hR hy hS e1 e2
  have hS' : p1.1 = p2.1 := funext fun h => by rw [s1 h, s2 h, m.1 h]
  have hX' : p1.2.1 = p2.2.1 := by
    rw [c1, c2]
    have : (fun i => ∑ h, x1.2.2 h i) = fun i => ∑ h, x2.2.2 h i := funext fun i => m.2.2.2 i
    rw [this]
  have hm' : p1.2.2 = p2.2.2 := by rw [l1, l2]
  exact Prod.ext hS' (Prod.ext hX' hm')

omit [Fintype J] in
/-- (iii) Exactly one path for every sequence of shocks and states. -/
theorem rpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (hβ : 0 < β) {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : RSt Hh J} (hp0 : ROk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → RSt Hh J, (Pa 0 = p0 ∧ ∀ t, RStep Av P y β F dS lr (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, ROk (Pa t)) ∧
      ∀ Qa : ℕ → RSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, RStep Av P y β F dS lr (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : {p : RSt Hh J // ROk p}) (n : ℕ) =>
    rstep_exists hAv P hy β F dS lr p.2.1 (ξ n) (σ n)
  let g : ℕ → {p : RSt Hh J // ROk p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, rstep_pos hy hβ hd1 hr0 hr1 p.2 (hf p n)⟩) t
  have hstep : ∀ t, RStep Av P y β F dS lr (g t).1 (ξ t) (σ t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact rstep_unique hy (g n).2.1 h1 (hstep n)

omit [Fintype J] in
/-- A failed project carries no capacity forward. -/
theorem reserve_failed {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} {β : ℝ}
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} {lr : J → ℝ} {p p' : RSt Hh J} {ξ : Ξ} {s : Sx}
    (hs : RStep Av P y β F dS lr p ξ s p') {j : J} (hF : F s j) : p'.2.1 j = 0 := by
  obtain ⟨x, -, -, hX', -⟩ := hs
  rw [hX']; unfold carry FailureLoop.Dd
  split_ifs <;> simp

end ReserveMaster

end

#print axioms ReserveMaster.rstep_exists
#print axioms ReserveMaster.rstep_unique
#print axioms ReserveMaster.rpath_exists_unique
#print axioms ReserveMaster.reserve_failed
