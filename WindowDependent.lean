import StationaryDependent
import GapStationary

/-! Stage 641 (draft): stationary share processes for DEPENDENT window sequences, including intermittent
contributions.

Stage 618 (`Contracting`) and 619 (windows) gave a unique stationary law for i.i.d. windows; 621 handled windows
with good and bad periods (intermittent contributions) for i.i.d. windows and left "dependence across windows is
not covered" OPEN. Here the windows form a two-sided sequence `ω : ℤ → A` with ANY dependence and every argument
is pathwise. `past ω t i = ω (t − 1 − i)` (stage 640).

(A) Abstract (any `Contracting T K C κ`, stage 618): `X ω t = Zlim T x₀ (past ω t)`.
    `X_mem`, `X_step : X (t+1) = T (ω t) (X t)`; `forward_dist`: every forward path from `K` is within `C κⁿ` of
    `X` at time `n`; `unique`: every two-sided solution in `K` equals `X`; `law_shift`: a shift-invariant law of
    `ω` gives a shift-invariant law of `X`.
(B) Windows with a contribution floor in every window (619): instantiate (A) with `WindowStationary.contracting`.
(C) Intermittent contributions (621's good windows `Gd`), dependent windows: on any path with infinitely many good
    windows in the past (`hΩ`, the condition depends on one `t` only, `past_Ω₀`), `Xg ω t = Zl … (past ω t)` solves
    the dynamics (`Xg_step`), is the unique two-sided solution in the simplex (`unique_gap`, via 621's uniform
    bound `back_dist`), and forward paths converge to it when good windows also recur in the future
    (`forward_gap`). Infinitely many good windows a.s. holds for any stationary ergodic window law with
    `P(good) > 0` (Birkhoff, stage 635), so this covers dependent windows with intermittent contributions.

Relation to stage 622 (EnvStationary): 622 already settles dependent windows a.s. and in law (Loynes–Brandt).
This stage is the PATHWISE complement: deterministic statements on each path (forward distance bound, uniqueness
among two-sided solutions on the path, the dynamics for every t ∈ ℤ). Not claimed: an explicit formula for the law.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory

namespace WindowDependent
open StationaryDependent (past T shift_past past_zero past_T)
open LetacGeneral (Zb Contracting)

/-! (A) The abstract two-sided construction. -/

section Abstract
variable {A : Type*} [Nonempty A] {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]
variable {Tm : A → S → S} {K : Set S} {C κ : ℝ}

/-- The stationary process. -/
def X (Tm : A → S → S) (x₀ : S) (ω : ℤ → A) (t : ℤ) : S := LetacGeneral.Zlim Tm x₀ (past ω t)

omit [Nonempty A] in
theorem X_mem (hc : Contracting Tm K C κ) {x₀ : S} (hx : x₀ ∈ K) (ω : ℤ → A) (t : ℤ) :
    X Tm x₀ ω t ∈ K :=
  LetacGeneral.Zlim_mem hc hx (past ω t)

omit [Nonempty A] in
/-- (A) `X` solves the dynamics. -/
theorem X_step (hc : Contracting Tm K C κ) {x₀ : S} (hx : x₀ ∈ K) (ω : ℤ → A) (t : ℤ) :
    X Tm x₀ ω (t + 1) = Tm (ω t) (X Tm x₀ ω t) := by
  unfold X
  rw [LetacGeneral.Zlim_fixed hc hx (past ω (t + 1)), shift_past, past_zero, add_sub_cancel_right]

omit [MetricSpace S] [CompleteSpace S] [Nonempty S] in
omit [Nonempty A] in
/-- Any two-sided solution is the backward composition of its own earlier values. -/
lemma Z_back (ω : ℤ → A) {Y : ℤ → S} (hYs : ∀ t, Y (t + 1) = Tm (ω t) (Y t)) :
    ∀ (n : ℕ) (t : ℤ), Zb Tm n (past ω t) (Y (t - n)) = Y t := by
  intro n
  induction n with
  | zero =>
    intro t
    show Y (t - ((0 : ℕ) : ℤ)) = Y t
    simp
  | succ n ih =>
    intro t
    show Tm (past ω t 0) (Zb Tm n (StationaryShares.shift (past ω t)) (Y (t - ((n + 1 : ℕ) : ℤ)))) = Y t
    rw [shift_past, show t - ((n + 1 : ℕ) : ℤ) = t - 1 - (n : ℤ) by push_cast; ring, ih, past_zero]
    conv_rhs => rw [← sub_add_cancel t 1, hYs]

omit [MetricSpace S] [CompleteSpace S] [Nonempty S] in
omit [Nonempty A] in
/-- A forward path from time `0` is the backward composition over `past ω n`. -/
lemma Z_forward (ω : ℤ → A) {x : ℕ → S} (hxs : ∀ n : ℕ, x (n + 1) = Tm (ω n) (x n)) :
    ∀ n : ℕ, Zb Tm n (past ω n) (x 0) = x n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show Tm (past ω ((n + 1 : ℕ) : ℤ) 0) (Zb Tm n (StationaryShares.shift (past ω ((n + 1 : ℕ) : ℤ))) (x 0)) = _
    rw [shift_past, past_zero, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih, hxs]

omit [Nonempty A] in
/-- (A) Every forward path from `K` tracks `X` geometrically. -/
theorem forward_dist (hc : Contracting Tm K C κ) {x₀ : S} (hx : x₀ ∈ K) (ω : ℤ → A) {x : ℕ → S}
    (hx0 : x 0 ∈ K) (hxs : ∀ n : ℕ, x (n + 1) = Tm (ω n) (x n)) (n : ℕ) :
    dist (x n) (X Tm x₀ ω n) ≤ C * κ ^ n := by
  have hX := Z_back ω (fun s => X_step hc hx ω s) n n
  rw [sub_self] at hX
  rw [← Z_forward ω hxs n, ← hX]
  exact hc.close n _ _ hx0 _ (X_mem hc hx ω 0)

omit [Nonempty A] in
theorem forward_tendsto (hc : Contracting Tm K C κ) {x₀ : S} (hx : x₀ ∈ K) (ω : ℤ → A) {x : ℕ → S}
    (hx0 : x 0 ∈ K) (hxs : ∀ n : ℕ, x (n + 1) = Tm (ω n) (x n)) :
    Tendsto (fun n : ℕ => dist (x n) (X Tm x₀ ω n)) atTop (𝓝 0) := by
  have hgeo : Tendsto (fun n : ℕ => C * κ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.κ0 hc.κ1).const_mul C
  exact squeeze_zero (fun _ => dist_nonneg) (forward_dist hc hx ω hx0 hxs) hgeo

omit [Nonempty A] in
/-- (A) Uniqueness among two-sided solutions in `K`. -/
theorem unique (hc : Contracting Tm K C κ) {x₀ : S} (hx : x₀ ∈ K) (ω : ℤ → A) {Y : ℤ → S}
    (hYK : ∀ t, Y t ∈ K) (hYs : ∀ t, Y (t + 1) = Tm (ω t) (Y t)) : Y = X Tm x₀ ω := by
  funext t
  have hgeo : Tendsto (fun n : ℕ => C * κ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.κ0 hc.κ1).const_mul C
  have hle : ∀ n : ℕ, dist (Y t) (X Tm x₀ ω t) ≤ C * κ ^ n := by
    intro n
    rw [← Z_back ω hYs n t, ← Z_back ω (fun s => X_step hc hx ω s) n t]
    exact hc.close n _ _ (hYK _) _ (X_mem hc hx ω _)
  exact dist_le_zero.1 (ge_of_tendsto' hgeo hle)

omit [CompleteSpace S] in
omit [Nonempty A] in
/-- (A) A shift-invariant law of the windows gives a shift-invariant law of `X`. -/
theorem law_shift [MeasurableSpace A] [MeasurableSpace S] {μ : Measure (ℤ → A)} {x₀ : S}
    (hT : Measurable (T : (ℤ → A) → (ℤ → A))) (hXm : Measurable fun ω => X Tm x₀ ω)
    (hinv : μ.map T = μ) :
    μ.map (fun ω t => X Tm x₀ ω (t + 1)) = μ.map (fun ω => X Tm x₀ ω) := by
  have hc : (fun ω t => X Tm x₀ ω (t + 1)) = (fun ω => X Tm x₀ ω) ∘ T := by
    funext ω t
    show LetacGeneral.Zlim Tm x₀ (past ω (t + 1)) = LetacGeneral.Zlim Tm x₀ (past (T ω) t)
    rw [past_T]
  rw [hc, ← Measure.map_map hXm hT, hinv]

end Abstract

/-! (B) Windows with a contribution floor in every window (stage 619), dependent windows. -/

section Windows
open WindowStationary (Tw Kset φK κ WBounds contracting)
variable {H : Type*} [Fintype H] [Nonempty H] {B : Type*} [Nonempty B]
variable {gW eW : B → ℕ → H → ℝ} {D : ℕ} {gmin G ε Dt : ℝ}

theorem window_unique (wb : WBounds gW eW D gmin G ε Dt) {x₀ : H → ℝ} (hx : x₀ ∈ Kset (φK gmin ε Dt D))
    (ω : ℤ → B) {Y : ℤ → H → ℝ} (hYK : ∀ t, Y t ∈ Kset (φK gmin ε Dt D))
    (hYs : ∀ t, Y (t + 1) = Tw gW eW D (ω t) (Y t)) : Y = X (Tw gW eW D) x₀ ω :=
  unique (contracting wb) hx ω hYK hYs

theorem window_step (wb : WBounds gW eW D gmin G ε Dt) {x₀ : H → ℝ} (hx : x₀ ∈ Kset (φK gmin ε Dt D))
    (ω : ℤ → B) (t : ℤ) : X (Tw gW eW D) x₀ ω (t + 1) = Tw gW eW D (ω t) (X (Tw gW eW D) x₀ ω t) :=
  X_step (contracting wb) hx ω t

theorem window_forward (wb : WBounds gW eW D gmin G ε Dt) {x₀ : H → ℝ} (hx : x₀ ∈ Kset (φK gmin ε Dt D))
    (ω : ℤ → B) {x : ℕ → H → ℝ} (hx0 : x 0 ∈ Kset (φK gmin ε Dt D))
    (hxs : ∀ n : ℕ, x (n + 1) = Tw gW eW D (ω n) (x n)) :
    Tendsto (fun n : ℕ => dist (x n) (X (Tw gW eW D) x₀ ω n)) atTop (𝓝 0) :=
  forward_tendsto (contracting wb) hx ω hx0 hxs

end Windows

/-! (C) Intermittent contributions (stage 621), dependent windows. -/

section Gap
open WindowStationary (Tw Sx κ)
open GapStationary (GBounds Good cnt C0 Ω₀ mem_Ω₀ back_dist κC_tendsto aeContracting cnt_mono cnt_good
  Zb_simplex)
variable {H : Type*} [Fintype H] [Nonempty H] {B : Type*} [Nonempty B]
variable {gW eW : B → ℕ → H → ℝ} {gmin G ε Dt : ℝ} {L : ℕ} {Gd : Set B}

omit [Nonempty B] in
/-- Infinitely many good windows in the past is a property of the path, not of the time. -/
theorem past_Ω₀ {ω : ℤ → B} {s : ℤ} (hs : past ω s ∈ Ω₀ Gd) (t : ℤ) : past ω t ∈ Ω₀ Gd := by
  rw [mem_Ω₀] at hs ⊢
  intro a
  obtain ⟨b, hb, hg⟩ := hs (a + (t - s).natAbs)
  refine ⟨(b + (t - s)).toNat, by omega, ?_⟩
  have e : t - 1 - (((b + (t - s)).toNat : ℕ) : ℤ) = s - 1 - (b : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  show ω (t - 1 - (((b + (t - s)).toNat : ℕ) : ℤ)) ∈ Gd
  rw [e]
  exact hg

/-- The stationary process with intermittent contributions. -/
def Xg (gW eW : B → ℕ → H → ℝ) (L : ℕ) (Gd : Set B) (x₀ : H → ℝ) (ω : ℤ → B) (t : ℤ) : H → ℝ :=
  LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀ (past ω t)

omit [Nonempty B] in
/-- (C) `Xg` solves the dynamics on paths with infinitely many good windows in the past. -/
theorem Xg_step (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty)
    {x₀ : H → ℝ} (hx : x₀ ∈ Sx) {ω : ℤ → B} (hΩ : past ω 0 ∈ Ω₀ Gd) (t : ℤ) :
    Xg gW eW L Gd x₀ ω (t + 1) = Tw gW eW (L + L) (ω t) (Xg gW eW L Gd x₀ ω t) := by
  unfold Xg
  rw [LetacAe.Zl_fixed (aeContracting gb hε hgood hne) hx (past_Ω₀ hΩ (t + 1)), shift_past, past_zero,
    add_sub_cancel_right]

omit [Nonempty B] in
theorem Xg_mem (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty)
    {x₀ : H → ℝ} (hx : x₀ ∈ Sx) (ω : ℤ → B) (t : ℤ) : Xg gW eW L Gd x₀ ω t ∈ Sx :=
  LetacAe.Zl_mem (aeContracting gb hε hgood hne) hx (past ω t)

omit [Nonempty B] in
/-- (C) Uniqueness among two-sided solutions in the simplex. -/
theorem unique_gap (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hne : Gd.Nonempty) {x₀ : H → ℝ} (hx : x₀ ∈ Sx) {ω : ℤ → B} (hΩ : past ω 0 ∈ Ω₀ Gd)
    {Y : ℤ → H → ℝ} (hYS : ∀ t, Y t ∈ Sx) (hYs : ∀ t, Y (t + 1) = Tw gW eW (L + L) (ω t) (Y t)) :
    Y = Xg gW eW L Gd x₀ ω := by
  funext t
  have hct := GapStationary.cnt_tendsto (past_Ω₀ hΩ t)
  have hlim : Tendsto (fun n => κ gmin G ε Dt L ^ (cnt Gd n (past ω t) - 1) * C0 gmin ε Dt L) atTop (𝓝 0) :=
    (κC_tendsto gb hε hgood hne).comp ((tendsto_sub_atTop_nat 1).comp hct)
  have hev : ∀ᶠ n in atTop, dist (Y t) (Xg gW eW L Gd x₀ ω t)
      ≤ κ gmin G ε Dt L ^ (cnt Gd n (past ω t) - 1) * C0 gmin ε Dt L := by
    filter_upwards [hct.eventually_ge_atTop 1] with n hn
    rw [← Z_back ω hYs n t,
      ← Z_back ω (fun s => Xg_step gb hε hgood hne hx hΩ s) n t]
    exact back_dist gb hε hgood (hYS _) (Xg_mem gb hε hgood hne hx ω _) hn
  exact dist_le_zero.1 (ge_of_tendsto hlim hev)

open Classical in
omit [Nonempty B] in
/-- Good windows among the first `n` forward windows. -/
lemma cnt_forward (ω : ℤ → B) (n : ℕ) :
    cnt Gd (n + 1) (past ω ((n + 1 : ℕ) : ℤ))
      = cnt Gd n (past ω (n : ℤ)) + (if ω n ∈ Gd then 1 else 0) := by
  classical
  show (if past ω ((n + 1 : ℕ) : ℤ) 0 ∈ Gd then 1 else 0)
      + cnt Gd n (StationaryShares.shift (past ω ((n + 1 : ℕ) : ℤ))) = _
  rw [shift_past, past_zero, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, add_comm]

omit [Nonempty B] in
lemma cnt_forward_tendsto {ω : ℤ → B} (hfut : ∀ a : ℕ, ∃ b : ℕ, a ≤ b ∧ ω b ∈ Gd) :
    Tendsto (fun n : ℕ => cnt Gd n (past ω n)) atTop atTop := by
  classical
  have hmono : Monotone fun n : ℕ => cnt Gd n (past ω n) :=
    monotone_nat_of_le_succ fun n => by
      show cnt Gd n (past ω n) ≤ cnt Gd (n + 1) (past ω ((n + 1 : ℕ) : ℤ))
      rw [cnt_forward]
      exact Nat.le_add_right _ _
  refine tendsto_atTop_atTop_of_monotone hmono fun M => ?_
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hab, hb⟩ := hfut a
    refine ⟨b + 1, ?_⟩
    show M + 1 ≤ cnt Gd (b + 1) (past ω ((b + 1 : ℕ) : ℤ))
    rw [cnt_forward, ite_eq_left hb]
    exact Nat.add_le_add_right (ha.trans (hmono hab)) 1

omit [Nonempty B] in
/-- (C) Forward convergence when good windows recur in the future (and in the past). -/
theorem forward_gap (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε)
    (hne : Gd.Nonempty) {x₀ : H → ℝ} (hx : x₀ ∈ Sx) {ω : ℤ → B} (hΩ : past ω 0 ∈ Ω₀ Gd)
    (hfut : ∀ a : ℕ, ∃ b : ℕ, a ≤ b ∧ ω b ∈ Gd) {x : ℕ → H → ℝ} (hx0 : x 0 ∈ Sx)
    (hxs : ∀ n : ℕ, x (n + 1) = Tw gW eW (L + L) (ω n) (x n)) :
    Tendsto (fun n : ℕ => dist (x n) (Xg gW eW L Gd x₀ ω n)) atTop (𝓝 0) := by
  have hct := cnt_forward_tendsto hfut
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
    ((κC_tendsto gb hε hgood hne).comp ((tendsto_sub_atTop_nat 1).comp hct))
  filter_upwards [hct.eventually_ge_atTop 1] with n hn
  have hX := Z_back ω (fun s => Xg_step gb hε hgood hne hx hΩ s) n n
  rw [sub_self] at hX
  rw [← Z_forward ω hxs n, ← hX]
  exact back_dist gb hε hgood hx0 (Xg_mem gb hε hgood hne hx ω 0) hn

omit [Nonempty H] in
omit [Nonempty B] in
/-- (C) Stationary windows give a stationary share process. -/
theorem law_shift_gap [MeasurableSpace B] {μ : Measure (ℤ → B)} {x₀ : H → ℝ}
    (hT : Measurable (T : (ℤ → B) → (ℤ → B))) (hXm : Measurable fun ω => Xg gW eW L Gd x₀ ω)
    (hinv : μ.map T = μ) :
    μ.map (fun ω t => Xg gW eW L Gd x₀ ω (t + 1)) = μ.map (fun ω => Xg gW eW L Gd x₀ ω) := by
  have hc : (fun ω t => Xg gW eW L Gd x₀ ω (t + 1)) = (fun ω => Xg gW eW L Gd x₀ ω) ∘ T := by
    funext ω t
    show LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀ (past ω (t + 1))
      = LetacAe.Zl (Tw gW eW (L + L)) (Ω₀ Gd) x₀ (past (T ω) t)
    rw [past_T]
  rw [hc, ← Measure.map_map hXm hT, hinv]

end Gap

end WindowDependent

end

#print axioms WindowDependent.unique
#print axioms WindowDependent.forward_tendsto
#print axioms WindowDependent.law_shift
#print axioms WindowDependent.window_unique
#print axioms WindowDependent.unique_gap
#print axioms WindowDependent.forward_gap
#print axioms WindowDependent.law_shift_gap
