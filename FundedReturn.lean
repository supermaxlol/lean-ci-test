import FundedCycle

/-! Stage 788: the reserve fund owns a share of production, so reserve income is a return on productive
Status: PROVED. The floor is conditional on a supplied dividend lower bound at every equilibrium. No primitive condition for a positive bound is proved. Joint failure gives zero. Kappa is a rule parameter. Its level is not pinned.
capital and not only a drawdown.

In 787 the fund held interest-free cash. Its income to households, `ρ B`, was paid from its balance and replenished
by contributions. Here the fund also holds an ownership tranche in every project: for each unit issued of project
`j`, the fund owns `g_j ≥ 0` further units that the project pays out of its output (a levy on production; household
payoffs `R` in the setup are net of it). The tranche share `g` may depend on the state and the shock, e.g. by vote.
The fund's dividend at the realised state `s` is

  `D = Σ_j g_j · R_{s j} · V_j`   (V_j = units installed),

so it is earned only from what the projects actually produce. Next fund: `(1 − ρ)B − claims + contributions + D`.

(i)   `rstep_exists`, `rstep_pos`, `rstep_unique`: the period is well defined (fund > 0 whatever happens).
(ii)  `return_accounts`: savings + consumption + next fund = net income + fund + dividend. The dividend is the only
      new resource, and it comes from output.
(iii) `return_lower`: next fund ≥ (1 − ρ)(1 − κ)B + D, with dividend D ≥ 0. (The step sets next fund − fund =
      τ·income + D − (1 − τ)(ρB + claims); this identity is not a separate theorem.)
(iv)  `dividend_zero_of_fail` (proved limit): in a joint-failure state (every listed project pays zero) the dividend
      is zero. Production cannot finance the fund when nothing is produced.
(v)   `long_floor`, `long_income_floor`: if in every equilibrium the tranche earns at least `d ≥ 0`, then along the
      gated path the fund never falls below `L = min(B₀, d / (1 − (1 − ρ)(1 − κ)))`, and each household's reserve
      income stays at least `ω_h ρ L`. With `d > 0` the floor does NOT decay: production sustains the reserve.
      Under joint failure `d = 0` and only 787's geometric floor remains.
(vi)  `GatedPath`: a generic evidence-gated path for any step relation (exists, preserves admissibility, unique):
      exactly one path, every executed date certified, append-only log, exact replay. Used here and reusable.

Not claimed: the fund trading in the market at prices (its tranche is fixed by rule at issue, not bought); a
condition on primitives alone that guarantees `d > 0` (it depends on equilibrium volumes and needs output in every
state); optimality of `g`, `ρ`, `κ`, `τ`. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

/-! ### A generic gated path -/
namespace GatedPath

variable {St Ξ Sx : Type*}

/-- Executed when certified, otherwise held. -/
def Gated (Step : St → Ξ → Sx → St → Prop) (cert : St → Ξ → Sx → Prop) (p : St) (ξ : Ξ) (s : Sx)
    (p' : St) : Prop :=
  (cert p ξ s ∧ Step p ξ s p') ∨ (¬ cert p ξ s ∧ p' = p)

/-- The transition as a function (the auditor's replay map). -/
def gnext (Step : St → Ξ → Sx → St → Prop) (p : St) (ξ : Ξ) (s : Sx) : St :=
  if h : ∃ p', Step p ξ s p' then Classical.choose h else p

/-- The gated path. -/
def gpath (Step : St → Ξ → Sx → St → Prop) (cert : St → Ξ → Sx → Prop) (p0 : St) (ξ : ℕ → Ξ)
    (σ : ℕ → Sx) : ℕ → St
  | 0 => p0
  | n + 1 => if cert (gpath Step cert p0 ξ σ n) (ξ n) (σ n)
      then gnext Step (gpath Step cert p0 ξ σ n) (ξ n) (σ n) else gpath Step cert p0 ξ σ n

/-- The public log. -/
def glogs (Step : St → Ξ → Sx → St → Prop) (cert : St → Ξ → Sx → Prop) (p0 : St) (ξ : ℕ → Ξ)
    (σ : ℕ → Sx) : ℕ → List (Ξ × Sx)
  | 0 => []
  | n + 1 => if cert (gpath Step cert p0 ξ σ n) (ξ n) (σ n)
      then glogs Step cert p0 ξ σ n ++ [(ξ n, σ n)] else glogs Step cert p0 ξ σ n

variable {Step : St → Ξ → Sx → St → Prop} {cert : St → Ξ → Sx → Prop} {p0 : St} {ξ : ℕ → Ξ} {σ : ℕ → Sx}

theorem gpath_succ (n : ℕ) : gpath Step cert p0 ξ σ (n + 1) =
    if cert (gpath Step cert p0 ξ σ n) (ξ n) (σ n)
      then gnext Step (gpath Step cert p0 ξ σ n) (ξ n) (σ n) else gpath Step cert p0 ξ σ n := rfl

theorem gnext_spec {p : St} {a : Ξ} {b : Sx} (hex : ∃ p', Step p a b p') : Step p a b (gnext Step p a b) := by
  unfold gnext; rw [dite_eq_left hex]; exact Classical.choose_spec hex

/-- Exactly one gated path; every state admissible. -/
theorem gated_path (Ok : St → Prop) (hex : ∀ p, Ok p → ∀ a b, ∃ p', Step p a b p')
    (hpos : ∀ p a b p', Ok p → Step p a b p' → Ok p')
    (huniq : ∀ p a b p1 p2, Ok p → Step p a b p1 → Step p a b p2 → p1 = p2) (hp0 : Ok p0) :
    (∀ t, Ok (gpath Step cert p0 ξ σ t)) ∧
    (∀ t, Gated Step cert (gpath Step cert p0 ξ σ t) (ξ t) (σ t) (gpath Step cert p0 ξ σ (t + 1))) ∧
    ∀ Qa : ℕ → St, Qa 0 = p0 → (∀ t, Gated Step cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = gpath Step cert p0 ξ σ := by
  have hok : ∀ t, Ok (gpath Step cert p0 ξ σ t) := by
    intro t
    induction t with
    | zero => exact hp0
    | succ n ih =>
        rw [gpath_succ]
        split_ifs
        · exact hpos _ _ _ _ ih (gnext_spec (hex _ ih _ _))
        · exact ih
  have hst : ∀ t, Gated Step cert (gpath Step cert p0 ξ σ t) (ξ t) (σ t) (gpath Step cert p0 ξ σ (t + 1)) := by
    intro t
    rw [gpath_succ]
    by_cases hc : cert (gpath Step cert p0 ξ σ t) (ξ t) (σ t)
    · left; refine ⟨hc, ?_⟩; rw [ite_eq_left hc]; exact gnext_spec (hex _ (hok t) _ _)
    · right; refine ⟨hc, ?_⟩; rw [ite_eq_right hc]
  refine ⟨hok, hst, fun Qa h0 hQ => ?_⟩
  funext t
  induction t with
  | zero => exact h0
  | succ n ih =>
      have h1 := hQ n
      rw [ih] at h1
      rcases h1 with ⟨c1, s1⟩ | ⟨c1, s1⟩ <;> rcases hst n with ⟨c2, s2⟩ | ⟨c2, s2⟩
      · exact huniq _ _ _ _ _ (hok n) s1 s2
      · exact absurd c1 c2
      · exact absurd c2 c1
      · rw [s1, s2]

/-- Every executed date was certified. -/
theorem executed_certified (n : ℕ) (hne : gpath Step cert p0 ξ σ (n + 1) ≠ gpath Step cert p0 ξ σ n) :
    cert (gpath Step cert p0 ξ σ n) (ξ n) (σ n) := by
  by_contra hc
  exact hne (by rw [gpath_succ, ite_eq_right hc])

/-- Every log entry is a certified date. -/
theorem logs_certified (t : ℕ) :
    ∀ e ∈ glogs Step cert p0 ξ σ t, ∃ i < t, cert (gpath Step cert p0 ξ σ i) (ξ i) (σ i) ∧ e = (ξ i, σ i) := by
  induction t with
  | zero => intro e he; simp [glogs] at he
  | succ n ih =>
      intro e he
      simp only [glogs] at he
      split_ifs at he with hc
      · rcases List.mem_append.1 he with h1 | h1
        · obtain ⟨i, hi, hci, rfl⟩ := ih e h1
          exact ⟨i, by omega, hci, rfl⟩
        · rw [List.mem_singleton] at h1
          exact ⟨n, by omega, hc, h1⟩
      · obtain ⟨i, hi, hci, rfl⟩ := ih e he
        exact ⟨i, by omega, hci, rfl⟩

/-- The log only grows. -/
theorem logs_prefix (t k : ℕ) : glogs Step cert p0 ξ σ t <+: glogs Step cert p0 ξ σ (t + k) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
      refine ih.trans ?_
      show glogs Step cert p0 ξ σ (t + k) <+: glogs Step cert p0 ξ σ (t + k + 1)
      simp only [glogs]
      split_ifs
      · exact List.prefix_append _ _
      · exact List.prefix_refl _

/-- Replay from the initial state and the log. -/
theorem replay (t : ℕ) :
    gpath Step cert p0 ξ σ t = (glogs Step cert p0 ξ σ t).foldl (fun q e => gnext Step q e.1 e.2) p0 := by
  induction t with
  | zero => rfl
  | succ n ih =>
      simp only [gpath, glogs]
      split_ifs
      · rw [List.foldl_append, ← ih]; rfl
      · exact ih

end GatedPath

namespace FundedReturn
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster FundedCycle

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The fund's dividend from its tranche. -/
def div {A : Finset J} (g : J → ℝ) (R : Sx → A → ℝ) (s : Sx) (u : Hh → A → ℝ) : ℝ :=
  ∑ i : A, g (i : J) * R s i * ∑ h, u h i

/-- One date with the fund's production tranche. -/
def RStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (g : FSt Hh J → Ξ → J → ℝ) (p : FSt Hh J) (ξ : Ξ) (s : Sx) (p' : FSt Hh J) : Prop :=
  ∃ x : (Hh → ℝ) × (Av p.1.2.1 → ℝ) × (Hh → Av p.1.2.1 → ℝ),
    IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
      (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x ∧
    p' = ((nS r p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2),
           carry r.F r.dS s (fun i => ∑ h, x.2.2 h i),
           fun j => EffortLearning.upd r.lr p.1.2.2 (MasterLoop.obs (P p.1.2.1 ξ p.1.2.2).R p.1.2.2 s) j),
          nB r p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2)
            + div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2)

variable {r : Rules Sx J Hh Ξ} {g : FSt Hh J → Ξ → J → ℝ} {Av : (J → ℝ) → Finset J}
  {p : FSt Hh J} {ξ : Ξ} {s : Sx}

omit [Fintype Sx] [Fintype J] in
theorem div_nonneg {A : Finset J} {g : J → ℝ} (hg : ∀ j, 0 ≤ g j) {R : Sx → A → ℝ} (hR : ∀ s i, 0 ≤ R s i)
    {u : Hh → A → ℝ} (hu : ∀ h i, 0 ≤ u h i) (s : Sx) : 0 ≤ div g R s u :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hg i) (hR s i)) (sum_nonneg fun h _ => hu h i)

omit [Fintype Sx] [Fintype J] in
/-- (iv) Proved limit: no output, no dividend. -/
theorem dividend_zero_of_fail {A : Finset J} (g : J → ℝ) {R : Sx → A → ℝ} {s : Sx} (hf : ∀ i, R s i = 0)
    (u : Hh → A → ℝ) : div g R s u = 0 := by
  unfold div; exact sum_eq_zero fun i _ => by rw [hf i, mul_zero, zero_mul]

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem rstep_exists [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hp : FOk p) (ξ : Ξ) (s : Sx) :
    ∃ p', RStep Av P r g p ξ s p' := by
  have : Nonempty (Av p.1.2.1) := (hAv p.1.2.1).to_subtype
  set Q := P p.1.2.1 ξ p.1.2.2
  obtain ⟨w, q, u, hw⟩ :=
    NegishiHetero.a3_hetero (c := Q.c) Q.hθ Q.hK Q.hπ Q.hπ1 Q.hR Q.hpay (yF_pos hr hp.2) hp.1.1
  exact ⟨_, (w, q, u), hw, rfl⟩

omit [Fintype J] in
/-- (iii) One date's fund: the 787 floor plus the dividend, and the dividend is nonnegative. -/
theorem return_lower {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r)
    (hg : ∀ p ξ j, 0 ≤ g p ξ j) (hp : FOk p) {p' : FSt Hh J} (hs : RStep Av P r g p ξ s p') :
    ∃ x : (Hh → ℝ) × (Av p.1.2.1 → ℝ) × (Hh → Av p.1.2.1 → ℝ),
      IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
        (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x ∧
      0 ≤ div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2 ∧
      (1 - r.ρ) * (1 - r.κ) * p.2 + div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2 ≤ p'.2 := by
  obtain ⟨x, hx, rfl⟩ := hs
  have hu := hx.2.1.1
  exact ⟨x, hx, div_nonneg (hg p ξ) (P p.1.2.1 ξ p.1.2.2).hR hu s,
    by have := fund_lower (ξ := ξ) (s := s) (Wv := fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s)
          (V := vol x.2.2) hr hp.2
       show _ ≤ _ + _; linarith⟩

omit [Fintype J] in
/-- (i) Admissibility is preserved. -/
theorem rstep_pos {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r)
    (hg : ∀ p ξ j, 0 ≤ g p ξ j) {p' : FSt Hh J} (hp : FOk p) (hs : RStep Av P r g p ξ s p') : FOk p' := by
  obtain ⟨x, -, hD, hB⟩ := return_lower hr hg hp hs
  obtain ⟨x', hx, rfl⟩ := hs
  obtain ⟨-, ⟨hu, -⟩, -⟩ := hx
  have hm0 := hp.1.2.2
  refine ⟨⟨fun h => nS_pos hr hp.2 h, fun j => ?_, fun j => ?_⟩,
    lt_of_lt_of_le (mul_pos (factor_pos hr) hp.2) (by linarith)⟩
  · show 0 ≤ carry r.F r.dS s (fun i => ∑ h, x'.2.2 h i) j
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
/-- (i) The next state is unique. -/
theorem rstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) (hp : FOk p)
    {p1 p2 : FSt Hh J} (h1 : RStep Av P r g p ξ s p1) (h2 : RStep Av P r g p ξ s p2) : p1 = p2 := by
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
  have hD : div (g p ξ) Q.R s x1.2.2 = div (g p ξ) Q.R s x2.2.2 := by
    unfold div; exact sum_congr rfl fun i _ => by rw [m.2.2.2 i]
  rw [hD, hW, hV, hC]

omit [Fintype J] in
/-- (ii) Accounts: the dividend is the only new resource. -/
theorem return_accounts {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r)
    {p' : FSt Hh J} (hs : RStep Av P r g p ξ s p') :
    ∃ (Wv : Hh → ℝ) (V : J → ℝ) (D : ℝ), p'.1.1 = nS r p ξ s Wv V ∧ p'.2 = nB r p ξ s Wv V + D ∧
      ∑ h, p'.1.1 h + ∑ h, cons r p ξ s Wv V h + p'.2 = ∑ h, r.Inc p ξ s Wv V h + p.2 + D ∧
      p'.2 - p.2 = r.τ * ∑ h, r.Inc p ξ s Wv V h + D - (1 - r.τ) * (r.ρ * p.2 + ∑ h, cl r p ξ s Wv V h) := by
  obtain ⟨x, -, rfl⟩ := hs
  refine ⟨_, _, _, rfl, rfl, ?_, ?_⟩
  · have := funded_accounts (ξ := ξ) (s := s) (Wv := fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s)
      (V := vol x.2.2) (p := p) hr
    show _ + _ + (_ + _) = _; linarith
  · have := fund_change (ξ := ξ) (s := s) (Wv := fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s)
      (V := vol x.2.2) (p := p) hr
    show _ + _ - _ = _; linarith

omit [Fintype J] in
/-- (v) The fund's long-run floor when the tranche earns at least `d` in every equilibrium. -/
theorem long_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    {d : ℝ} (_hd : 0 ≤ d)
    (hdiv : ∀ (p : FSt Hh J) (ξ : Ξ) (s : Sx) (x : (Hh → ℝ) × (Av p.1.2.1 → ℝ) × (Hh → Av p.1.2.1 → ℝ)),
      IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
        (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x → d ≤ div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2)
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) :
    min p0.2 (d / (1 - (1 - r.ρ) * (1 - r.κ))) ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).2 := by
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  set c := (1 - r.ρ) * (1 - r.κ)
  have hc0 : 0 < c := factor_pos hr
  have hc1 : c < 1 := by
    have h1 : 0 ≤ 1 - r.κ := by linarith [hr.hκ1]
    have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
    have h3 : 1 - r.ρ < 1 := by linarith [hr.hρ0]
    have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
    calc c = (1 - r.ρ) * (1 - r.κ) := rfl
      _ < 1 * (1 - r.κ) := mul_lt_mul_of_pos_right h3 h4
      _ ≤ 1 := by linarith
  set L := min p0.2 (d / (1 - c))
  have hL : (1 - c) * L ≤ d := by
    have := min_le_right p0.2 (d / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * (d / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = d := by field_simp
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
      · obtain ⟨x, hx, -, hB⟩ := return_lower hr hg (hok n) hs
        have := hdiv _ (ξ n) (σ n) x hx
        have h2 := mul_le_mul_of_nonneg_left ih hc0.le
        linarith
      · rw [he]; exact ih

omit [Fintype J] in
/-- (v) Reserve income keeps a non-decaying floor. -/
theorem long_income_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    {d : ℝ} (hd : 0 < d)
    (hdiv : ∀ (p : FSt Hh J) (ξ : Ξ) (s : Sx) (x : (Hh → ℝ) × (Av p.1.2.1 → ℝ) × (Hh → Av p.1.2.1 → ℝ)),
      IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
        (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x → d ≤ div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2)
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ)
    (h : Hh) :
    0 < r.ω h * (r.ρ * min p0.2 (d / (1 - (1 - r.ρ) * (1 - r.κ)))) ∧
      r.ω h * (r.ρ * min p0.2 (d / (1 - (1 - r.ρ) * (1 - r.κ))))
        ≤ yF r (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).2 h := by
  have hc1 : (1 - r.ρ) * (1 - r.κ) < 1 := by
    have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
    have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
    nlinarith [hr.hρ0]
  have hLpos : 0 < min p0.2 (d / (1 - (1 - r.ρ) * (1 - r.κ))) :=
    lt_min hp0.2 (div_pos hd (by linarith))
  refine ⟨mul_pos (hr.hω h) (mul_pos hr.hρ0 hLpos), ?_⟩
  unfold yF
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (long_floor hAv P hr hg hd.le hdiv cert hp0 ξ σ t) hr.hρ0.le) (hr.hω h).le

#print axioms GatedPath.gated_path
#print axioms GatedPath.executed_certified
#print axioms GatedPath.logs_certified
#print axioms GatedPath.logs_prefix
#print axioms GatedPath.replay
#print axioms FundedReturn.div_nonneg
#print axioms FundedReturn.dividend_zero_of_fail
#print axioms FundedReturn.rstep_exists
#print axioms FundedReturn.return_lower
#print axioms FundedReturn.rstep_pos
#print axioms FundedReturn.rstep_unique
#print axioms FundedReturn.return_accounts
#print axioms FundedReturn.long_floor
#print axioms FundedReturn.long_income_floor

end FundedReturn

end
