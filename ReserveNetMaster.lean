import ReserveMaster

/-! Stage 754b (draft): 711's features (state-dependent retention, net-income/vote rules) on the reserve master loop
(T2c of CLOSE_PLAN_2).

711 runs net-income control votes and a retention rule `Λ(p, ξ, s) ∈ [0, 1]` inside 703's storage loop. Here the
same two features sit on 754's reserve loop:
- retention `Lam p ξ s > 0` may depend on the state, the shock and the realised state (a vote, 712, or a policy);
- the realised net income of each household is `Inc p ξ s Wv V h ≥ 0`, where `Wv` is the profile of state wealths
  and `V` the issue volumes of the date's equilibrium. Any rule of that form fits: operating cost and outside claims
  netted with limited liability (690/699/700), or a control vote whose outcome depends on wealths and volumes.
(i)   `nvstep_exists`, `nvstep_pos`: a next state exists and is admissible.
(ii)  `nvstep_unique`, `nvpath_exists_unique`: exactly one path, for any number of issues, by 753, because state
      wealths and volumes are unique even when individual holdings are not.
Not claimed: vote rules that weight households by their INDIVIDUAL holdings of each issue (as 705/711 do) when issues
are redundant: those holdings are not unique (666), so such a vote need not be well defined. With linearly
independent payoff columns (or one issue, 752) holdings are unique and the rule is covered by taking it as a
function of `Wv` (each household's holdings are then recovered from its state wealth). Retention rules that depend
on the current date's prices.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace ReserveNetMaster
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Issue volumes, extended by zero off the menu. -/
def vol {A : Finset J} (u : Hh → A → ℝ) (j : J) : ℝ := if hj : j ∈ A then ∑ h, u h ⟨j, hj⟩ else 0

/-- One date: reserve equilibrium, net incomes by rule, state-dependent retention. -/
def NVStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (y : Hh → ℝ) (Lam : RSt Hh J → Ξ → Sx → ℝ) (Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ)
    (F : Sx → J → Prop) (dS : Sx → J → ℝ) (lr : J → ℝ)
    (p : RSt Hh J) (ξ : Ξ) (s : Sx) (p' : RSt Hh J) : Prop :=
  ∃ x : (Hh → ℝ) × (Av p.2.1 → ℝ) × (Hh → Av p.2.1 → ℝ),
    IsEq (P p.2.1 ξ p.2.2).θ (P p.2.1 ξ p.2.2).K (P p.2.1 ξ p.2.2).c (P p.2.1 ξ p.2.2).π
      (P p.2.1 ξ p.2.2).R y p.1 x ∧
    (∀ h, p'.1 h = Lam p ξ s *
      (Inc p ξ s (fun k => W (P p.2.1 ξ p.2.2).R (x.2.2 k) s) (vol x.2.2) h + y h)) ∧
    p'.2.1 = carry F dS s (fun i => ∑ h, x.2.2 h i) ∧
    p'.2.2 = fun j => EffortLearning.upd lr p.2.2 (MasterLoop.obs (P p.2.1 ξ p.2.2).R p.2.2 s) j

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
theorem nvstep_exists [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    (Lam : RSt Hh J → Ξ → Sx → ℝ) (Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ)
    (F : Sx → J → Prop) (dS : Sx → J → ℝ) (lr : J → ℝ) {p : RSt Hh J} (hS : ∀ h, 0 < p.1 h) (ξ : Ξ) (s : Sx) :
    ∃ p', NVStep Av P y Lam Inc F dS lr p ξ s p' := by
  have : Nonempty (Av p.2.1) := (hAv p.2.1).to_subtype
  set Q := P p.2.1 ξ p.2.2
  obtain ⟨w, q, u, hw⟩ := NegishiHetero.a3_hetero (c := Q.c) Q.hθ Q.hK Q.hπ Q.hπ1 Q.hR Q.hpay hy hS
  exact ⟨(fun h => Lam p ξ s * (Inc p ξ s (fun k => W Q.R (u k) s) (vol u) h + y h),
    carry F dS s (fun i => ∑ h, u h i),
    fun j => EffortLearning.upd lr p.2.2 (MasterLoop.obs Q.R p.2.2 s) j), (w, q, u), hw, fun h => rfl, rfl, rfl⟩

omit [Fintype J] in
theorem nvstep_pos {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {Lam : RSt Hh J → Ξ → Sx → ℝ} (hL : ∀ p ξ s, 0 < Lam p ξ s)
    {Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ} (hI : ∀ p ξ s Wv V h, 0 ≤ Inc p ξ s Wv V h)
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p p' : RSt Hh J} {ξ : Ξ} {s : Sx}
    (hp : ROk p) (hs : NVStep Av P y Lam Inc F dS lr p ξ s p') : ROk p' := by
  obtain ⟨x, hx, hS', hX', hm'⟩ := hs
  obtain ⟨-, ⟨hu, -⟩, -⟩ := hx
  obtain ⟨-, -, hm0⟩ := hp
  refine ⟨fun h => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hS' h]
    exact mul_pos (hL p ξ s) (by linarith [hy h, hI p ξ s (fun k => W (P p.2.1 ξ p.2.2).R (x.2.2 k) s) (vol x.2.2) h])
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
theorem nvstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {Lam : RSt Hh J → Ξ → Sx → ℝ} {Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ}
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} {lr : J → ℝ} {p : RSt Hh J} (hS : ∀ h, 0 < p.1 h)
    {ξ : Ξ} {s : Sx} {p1 p2 : RSt Hh J} (h1 : NVStep Av P y Lam Inc F dS lr p ξ s p1)
    (h2 : NVStep Av P y Lam Inc F dS lr p ξ s p2) : p1 = p2 := by
  obtain ⟨x1, e1, s1, c1, l1⟩ := h1
  obtain ⟨x2, e2, s2, c2, l2⟩ := h2
  set Q := P p.2.1 ξ p.2.2
  have m := MultiIssueUnique.multi_unique Q.hθ Q.hπ Q.hR hy hS e1 e2
  have hW : (fun k => W Q.R (x1.2.2 k) s) = fun k => W Q.R (x2.2.2 k) s :=
    funext fun k => by rw [m.1 k]
  have hV : vol x1.2.2 = vol x2.2.2 := funext fun j => by
    unfold vol; split_ifs with hj
    · exact m.2.2.2 ⟨j, hj⟩
    · rfl
  have hS' : p1.1 = p2.1 := funext fun h => by rw [s1 h, s2 h, hW, hV]
  have hX' : p1.2.1 = p2.2.1 := by
    rw [c1, c2]
    have : (fun i => ∑ h, x1.2.2 h i) = fun i => ∑ h, x2.2.2 h i := funext fun i => m.2.2.2 i
    rw [this]
  have hm' : p1.2.2 = p2.2.2 := by rw [l1, l2]
  exact Prod.ext hS' (Prod.ext hX' hm')

omit [Fintype J] in
theorem nvpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {Lam : RSt Hh J → Ξ → Sx → ℝ} (hL : ∀ p ξ s, 0 < Lam p ξ s)
    {Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ} (hI : ∀ p ξ s Wv V h, 0 ≤ Inc p ξ s Wv V h)
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : RSt Hh J} (hp0 : ROk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → RSt Hh J, (Pa 0 = p0 ∧ ∀ t, NVStep Av P y Lam Inc F dS lr (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, ROk (Pa t)) ∧
      ∀ Qa : ℕ → RSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NVStep Av P y Lam Inc F dS lr (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : {p : RSt Hh J // ROk p}) (n : ℕ) =>
    nvstep_exists hAv P hy Lam Inc F dS lr p.2.1 (ξ n) (σ n)
  let g : ℕ → {p : RSt Hh J // ROk p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, nvstep_pos hy hL hI hd1 hr0 hr1 p.2 (hf p n)⟩) t
  have hstep : ∀ t, NVStep Av P y Lam Inc F dS lr (g t).1 (ξ t) (σ t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact nvstep_unique hy (g n).2.1 h1 (hstep n)

end ReserveNetMaster

end

#print axioms ReserveNetMaster.nvstep_exists
#print axioms ReserveNetMaster.nvstep_unique
#print axioms ReserveNetMaster.nvpath_exists_unique
