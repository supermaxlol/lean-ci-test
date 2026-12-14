import LetacGeneral
import IntermittentForgetting

/-! Stage 619 (draft): a unique stationary share law, and convergence in law to it, when households contribute only
some of the time.

Time is cut into windows of `D` periods. A window `b ∈ B` carries the returns `gW b s` and contributions `eW b s` for
its periods `s < D`, with `gmin ≤ g ≤ G` (`gmin > 0`), `e ≥ 0`, `∑ g + ∑ e ≤ Dt`, and every household contributing at
least `ε > 0` in some period of every window (`WBounds`). Inside a window households may skip any periods, and the
periods of a window may be dependent; windows are i.i.d. with law `ν` (i.i.d. periods are the special case `B = ℕ → A`
with `ν` the law of `D` i.i.d. periods).

The window map is `Tw b = next(·, b, D−1) ∘ … ∘ next(·, b, 0)`.
(i)   `run_decay`, `run_contrib`: inside a window a share falls by at most the factor `c = gmin/Dt` per period, and a
      contribution lifts it to `ε/Dt` (stage 610 `step_lower`, `contrib_floor`).
(ii)  `maps`: from any share vector, one window lands in `K = {x ≥ φK, ∑ x = 1}`, `φK = (ε/Dt) cᴰ`. `K` is closed.
(iii) `window_contract`: for starts in `K`, one window shrinks the ratio bound `R` to `1 + κ (R − 1)`,
      `κ = (1 − a)/(1 + a) < 1`, `a = (1 − G/(G+ε)) φK cᴰ` (stage 616 `forget_block`, run on the window repeated).
(iv)  `contracting`: backward compositions of windows bring any two starts in `K` within `(1/φK² − 1) κⁿ`; each
      window map is continuous on `K`. So stage 618 `Contracting` holds.
(v)   `stationary`, `unique`, `converge`: the window chain has a stationary law `π`, it is the only stationary law
      carried by `K` (every stationary law is, by (ii)), and from every start in `K` the chain converges to `π` in law.

This closes, in the bounded-gaps case, the item left on paper in stage 616. Unbounded gaps remain OPEN.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory Filter Finset

namespace WindowStationary
open ShareDynamics ShareForgetting IntermittentContrib

variable {H : Type*} [Fintype H] [Nonempty H] {B : Type*}

/-- Standing bounds on windows. -/
structure WBounds (gW eW : B → ℕ → H → ℝ) (D : ℕ) (gmin G ε Dt : ℝ) : Prop where
  hgmin : 0 < gmin
  hg : ∀ b s h, gmin ≤ gW b s h
  hgG : ∀ b s h, gW b s h ≤ G
  he : ∀ b s h, 0 ≤ eW b s h
  hD : ∀ b s, ∑ k, gW b s k + ∑ k, eW b s k ≤ Dt
  hε : 0 < ε
  hwin : ∀ b h, ∃ s, s < D ∧ ε ≤ eW b s h

variable (gW eW : B → ℕ → H → ℝ) (D : ℕ)

/-- The first `s` periods of window `b`. -/
def run (b : B) : ℕ → (H → ℝ) → (H → ℝ)
  | 0, x => x
  | s + 1, x => next (run b s x) (gW b s) (eW b s)

/-- The window map. -/
def Tw (b : B) (x : H → ℝ) : H → ℝ := run gW eW b D x

/-- The share path that repeats window `b`. -/
def pathW (b : B) (z : H → ℝ) : ℕ → H → ℝ
  | 0 => z
  | t + 1 => next (pathW b z t) (gW b (t % D)) (eW b (t % D))

/-- Share vectors. -/
def Sx : Set (H → ℝ) := {x | (∀ h, 0 ≤ x h) ∧ ∑ k, x k = 1}

/-- Share vectors above a floor. -/
def Kset (φ : ℝ) : Set (H → ℝ) := {x | (∀ h, φ ≤ x h) ∧ ∑ k, x k = 1}

/-- The floor reached after one window. -/
def φK (gmin ε Dt : ℝ) (D : ℕ) : ℝ := ε / Dt * (gmin / Dt) ^ D

variable {gW eW D} {gmin G ε Dt : ℝ}

theorem le_one_mul {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (_hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

section consts
variable (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B]
include wb

omit [Nonempty H] [Nonempty B] in
theorem g_le (b : B) (s : ℕ) (h : H) : gW b s h ≤ Dt := by
  have h1 : gW b s h ≤ ∑ k, gW b s k :=
    single_le_sum (fun k _ => wb.hgmin.le.trans (wb.hg b s k)) (mem_univ h)
  have h2 : 0 ≤ ∑ k, eW b s k := sum_nonneg fun k _ => wb.he b s k
  linarith [wb.hD b s]

theorem Dt_pos : 0 < Dt :=
  wb.hgmin.trans_le ((wb.hg (Classical.arbitrary B) 0 (Classical.arbitrary H)).trans (g_le wb _ _ _))

theorem c_pos : 0 < gmin / Dt := div_pos wb.hgmin (Dt_pos wb)

theorem c_le : gmin / Dt ≤ 1 :=
  (div_le_one (Dt_pos wb)).2 ((wb.hg (Classical.arbitrary B) 0 (Classical.arbitrary H)).trans (g_le wb _ _ _))

theorem ε_le : ε ≤ Dt := by
  obtain ⟨s, -, hs⟩ := wb.hwin (Classical.arbitrary B) (Classical.arbitrary H)
  have h1 : eW (Classical.arbitrary B) s (Classical.arbitrary H) ≤ ∑ k, eW (Classical.arbitrary B) s k :=
    single_le_sum (fun k _ => wb.he _ s k) (mem_univ _)
  have h2 : 0 ≤ ∑ k, gW (Classical.arbitrary B) s k :=
    sum_nonneg fun k _ => wb.hgmin.le.trans (wb.hg _ s k)
  linarith [wb.hD (Classical.arbitrary B) s]

theorem D_pos : 0 < D := by
  obtain ⟨s, hs, -⟩ := wb.hwin (Classical.arbitrary B) (Classical.arbitrary H)
  omega

theorem φK_pos : 0 < φK gmin ε Dt D :=
  mul_pos (div_pos wb.hε (Dt_pos wb)) (pow_pos (c_pos wb) D)

theorem φK_le : φK gmin ε Dt D ≤ 1 :=
  le_one_mul (div_pos wb.hε (Dt_pos wb)).le ((div_le_one (Dt_pos wb)).2 (ε_le wb))
    (pow_nonneg (c_pos wb).le D) (pow_le_one₀ (c_pos wb).le (c_le wb))

end consts

/-! (i) Inside a window. -/

omit [Nonempty H] in
theorem step_simplex (wb : WBounds gW eW D gmin G ε Dt) (b : B) (s : ℕ) {x : H → ℝ} (hx : x ∈ Sx) :
    next x (gW b s) (eW b s) ∈ Sx := by
  have hpos := raw_sum_pos hx.1 hx.2 (wb.he b s) wb.hgmin (wb.hg b s)
  refine ⟨fun h => ?_, shares_sum hpos⟩
  unfold next raw
  exact div_nonneg (by nlinarith [hx.1 h, wb.hgmin.le.trans (wb.hg b s h), wb.he b s h]) hpos.le

omit [Nonempty H] in
theorem run_simplex (wb : WBounds gW eW D gmin G ε Dt) (b : B) {x : H → ℝ} (hx : x ∈ Sx) :
    ∀ s, run gW eW b s x ∈ Sx := by
  intro s
  induction s with
  | zero => exact hx
  | succ s ih => exact step_simplex wb b s ih

theorem step_decay (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) (s : ℕ) {x : H → ℝ}
    (hx : x ∈ Sx) (h : H) : gmin / Dt * x h ≤ next x (gW b s) (eW b s) h := by
  have hDt := Dt_pos wb
  have hl := step_lower hx.1 hx.2 (wb.he b s) wb.hgmin (wb.hg b s) (wb.hD b s) h
  have : gmin / Dt * x h ≤ x h * gW b s h / Dt := by
    rw [show gmin / Dt * x h = x h * gmin / Dt by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (wb.hg b s h) (hx.1 h)) hDt.le
  exact this.trans hl

theorem run_decay (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {x : H → ℝ} (hx : x ∈ Sx)
    (h : H) : ∀ s, (gmin / Dt) ^ s * x h ≤ run gW eW b s x h := by
  intro s
  induction s with
  | zero => simp [run]
  | succ s ih =>
    have hc := (c_pos wb).le
    calc (gmin / Dt) ^ (s + 1) * x h = gmin / Dt * ((gmin / Dt) ^ s * x h) := by ring
      _ ≤ gmin / Dt * run gW eW b s x h := mul_le_mul_of_nonneg_left ih hc
      _ ≤ run gW eW b (s + 1) x h := step_decay wb b s (run_simplex wb b hx s) h

theorem run_contrib (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {x : H → ℝ} (hx : x ∈ Sx)
    {h : H} {s₀ : ℕ} (he : ε ≤ eW b s₀ h) :
    ∀ r, ε / Dt * (gmin / Dt) ^ r ≤ run gW eW b (s₀ + 1 + r) x h := by
  intro r
  induction r with
  | zero =>
    have hy := run_simplex wb b hx s₀
    rw [pow_zero, mul_one, add_zero]
    exact contrib_floor hy.1 hy.2 (wb.he b s₀) wb.hgmin (wb.hg b s₀) (wb.hD b s₀) wb.hε he
  | succ r ih =>
    have hc := (c_pos wb).le
    calc ε / Dt * (gmin / Dt) ^ (r + 1) = gmin / Dt * (ε / Dt * (gmin / Dt) ^ r) := by ring
      _ ≤ gmin / Dt * run gW eW b (s₀ + 1 + r) x h := mul_le_mul_of_nonneg_left ih hc
      _ ≤ run gW eW b (s₀ + 1 + (r + 1)) x h :=
          step_decay wb b (s₀ + 1 + r) (run_simplex wb b hx _) h

/-! (ii) One window lands above the floor. -/

theorem maps_Sx (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {x : H → ℝ} (hx : x ∈ Sx) :
    Tw gW eW D b x ∈ Kset (φK gmin ε Dt D) := by
  refine ⟨fun h => ?_, (run_simplex wb b hx D).2⟩
  obtain ⟨s₀, hs₀, he⟩ := wb.hwin b h
  have hr := run_contrib wb b hx he (D - 1 - s₀)
  have hD : s₀ + 1 + (D - 1 - s₀) = D := by omega
  rw [hD] at hr
  have hc := c_pos wb
  have hpow : (gmin / Dt) ^ D ≤ (gmin / Dt) ^ (D - 1 - s₀) :=
    pow_le_pow_of_le_one hc.le (c_le wb) (by omega)
  unfold φK Tw
  calc ε / Dt * (gmin / Dt) ^ D ≤ ε / Dt * (gmin / Dt) ^ (D - 1 - s₀) :=
        mul_le_mul_of_nonneg_left hpow (div_pos wb.hε (Dt_pos wb)).le
    _ ≤ run gW eW b D x h := hr

omit [Nonempty H] in
theorem K_sub {φ : ℝ} (hφ : 0 ≤ φ) {x : H → ℝ} (hx : x ∈ Kset φ) : x ∈ Sx :=
  ⟨fun h => hφ.trans (hx.1 h), hx.2⟩

omit [Nonempty H] in
theorem K_closed (φ : ℝ) : IsClosed (Kset (H := H) φ) := by
  have h1 : IsClosed {x : H → ℝ | ∀ h, φ ≤ x h} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)
  have h2 : IsClosed {x : H → ℝ | ∑ k, x k = 1} :=
    isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
  exact h1.inter h2

/-! Continuity of the window map. -/

omit [Nonempty H] in
theorem next_contOn (wb : WBounds gW eW D gmin G ε Dt) (b : B) (s : ℕ) :
    ContinuousOn (fun x : H → ℝ => next x (gW b s) (eW b s)) Sx := by
  have hraw : ∀ h, Continuous fun x : H → ℝ => raw x (gW b s) (eW b s) h := fun h => by
    unfold raw
    exact ((continuous_apply h).mul continuous_const).add continuous_const
  have hsum : Continuous fun x : H → ℝ => ∑ k, raw x (gW b s) (eW b s) k :=
    continuous_finsetSum _ fun k _ => hraw k
  refine continuousOn_pi.2 fun h => ?_
  exact (hraw h).continuousOn.div hsum.continuousOn fun x hx =>
    (raw_sum_pos hx.1 hx.2 (wb.he b s) wb.hgmin (wb.hg b s)).ne'

omit [Nonempty H] in
theorem run_contOn (wb : WBounds gW eW D gmin G ε Dt) (b : B) :
    ∀ s, ContinuousOn (run gW eW b s) Sx := by
  intro s
  induction s with
  | zero => exact continuousOn_id
  | succ s ih =>
    exact (next_contOn wb b s).comp ih fun x hx => run_simplex wb b hx s

/-! (iii) One window contracts. -/

omit [Nonempty H] in
theorem path_simplex (wb : WBounds gW eW D gmin G ε Dt) (b : B) {z : H → ℝ} (hz : z ∈ Sx) :
    ∀ t, pathW gW eW D b z t ∈ Sx := by
  intro t
  induction t with
  | zero => exact hz
  | succ t ih => exact step_simplex wb b _ ih

omit [Nonempty H] in
theorem path_run (b : B) (z : H → ℝ) (j : ℕ) :
    ∀ s, s ≤ D → pathW gW eW D b z (j * D + s) = run gW eW b s (pathW gW eW D b z (j * D)) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hmod : (j * D + s) % D = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    show next (pathW gW eW D b z (j * D + s)) (gW b ((j * D + s) % D)) (eW b ((j * D + s) % D))
      = next (run gW eW b s (pathW gW eW D b z (j * D))) (gW b s) (eW b s)
    rw [hmod, ih (by omega)]

omit [Nonempty H] in
theorem path_window (b : B) (z : H → ℝ) (j : ℕ) :
    pathW gW eW D b z ((j + 1) * D) = Tw gW eW D b (pathW gW eW D b z (j * D)) := by
  rw [show (j + 1) * D = j * D + D by ring]
  exact path_run b z j D le_rfl

theorem path_K (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {z : H → ℝ}
    (hz : z ∈ Kset (φK gmin ε Dt D)) : ∀ j, pathW gW eW D b z (j * D) ∈ Kset (φK gmin ε Dt D) := by
  intro j
  induction j with
  | zero => rw [Nat.zero_mul]; exact hz
  | succ j ih =>
    rw [path_window]
    exact maps_Sx wb b (K_sub (φK_pos wb).le ih)

theorem path_floor (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {z : H → ℝ}
    (hz : z ∈ Kset (φK gmin ε Dt D)) (t : ℕ) (h : H) :
    φK gmin ε Dt D * (gmin / Dt) ^ D ≤ pathW gW eW D b z t h := by
  have hD := D_pos wb
  have hlt : t % D < D := Nat.mod_lt _ hD
  have ht : t / D * D + t % D = t := Nat.div_add_mod' t D
  have hr := path_run (gW := gW) (eW := eW) b z (t / D) (t % D) hlt.le
  rw [ht] at hr
  have hK := path_K wb b hz (t / D)
  have hdec := run_decay wb b (K_sub (φK_pos wb).le hK) h (t % D)
  have hc := c_pos wb
  have hpow : (gmin / Dt) ^ D ≤ (gmin / Dt) ^ (t % D) := pow_le_pow_of_le_one hc.le (c_le wb) hlt.le
  rw [hr]
  calc φK gmin ε Dt D * (gmin / Dt) ^ D ≤ φK gmin ε Dt D * (gmin / Dt) ^ (t % D) :=
        mul_le_mul_of_nonneg_left hpow (φK_pos wb).le
    _ ≤ (gmin / Dt) ^ (t % D) * pathW gW eW D b z (t / D * D) h := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hK.1 h) (pow_nonneg hc.le _)
    _ ≤ run gW eW b (t % D) (pathW gW eW D b z (t / D * D)) h := hdec

/-- (iii) One window shrinks the ratio bound. -/
theorem window_contract (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] (b : B) {x y : H → ℝ}
    (hx : x ∈ Kset (φK gmin ε Dt D)) (hy : y ∈ Kset (φK gmin ε Dt D)) {R : ℝ} (hR : Rb x y R) :
    Rb (Tw gW eW D b x) (Tw gW eW D b y)
      (1 + (1 - (1 - G / (G + ε)) * (φK gmin ε Dt D * (gmin / Dt) ^ D)) /
        (1 + (1 - G / (G + ε)) * (φK gmin ε Dt D * (gmin / Dt) ^ D)) * (R - 1)) := by
  have hφ : 0 < φK gmin ε Dt D * (gmin / Dt) ^ D := mul_pos (φK_pos wb) (pow_pos (c_pos wb) D)
  have hxS := K_sub (φK_pos wb).le hx
  have hyS := K_sub (φK_pos wb).le hy
  have hfb := IntermittentForgetting.forget_block (x := pathW gW eW D b x) (yy := pathW gW eW D b y)
    (g := fun t => gW b (t % D)) (e := fun t => eW b (t % D)) (D := D) hφ
    (fun t h => (path_simplex wb b hxS t).1 h) (fun h => (φK_pos wb).trans_le (hx.1 h))
    (fun t => (path_simplex wb b hxS t).2) (fun t h => path_floor wb b hy t h)
    (fun t => (path_simplex wb b hyS t).2) (fun t h => wb.he b _ h) wb.hgmin (fun t h => wb.hg b _ h)
    (fun t h => wb.hgG b _ h) wb.hε (fun t => rfl) (fun t => rfl)
    (fun h => by
      obtain ⟨s, hs, hes⟩ := wb.hwin b h
      exact ⟨s, hs, by simp only [Nat.mod_eq_of_lt hs]; exact hes⟩) hR
  have ex := path_run (gW := gW) (eW := eW) b x 0 D le_rfl
  have ey := path_run (gW := gW) (eW := eW) b y 0 D le_rfl
  simp only [Nat.zero_mul, Nat.zero_add] at ex ey
  rw [ex, ey] at hfb
  exact hfb

/-! (iv) Backward compositions contract: stage 618's hypotheses hold. -/

/-- The contraction factor per window. -/
def κ (gmin G ε Dt : ℝ) (D : ℕ) : ℝ :=
  (1 - (1 - G / (G + ε)) * (φK gmin ε Dt D * (gmin / Dt) ^ D)) /
    (1 + (1 - G / (G + ε)) * (φK gmin ε Dt D * (gmin / Dt) ^ D))

theorem κ_bounds (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] :
    0 ≤ κ gmin G ε Dt D ∧ κ gmin G ε Dt D < 1 := by
  set φ := φK gmin ε Dt D * (gmin / Dt) ^ D with hφdef
  have hφ : 0 < φ := mul_pos (φK_pos wb) (pow_pos (c_pos wb) D)
  have hφ1 : φ ≤ 1 := le_one_mul (φK_pos wb).le (φK_le wb) (pow_nonneg (c_pos wb).le D)
    (pow_le_one₀ (c_pos wb).le (c_le wb))
  have hG : 0 ≤ G := (wb.hgmin.le.trans (wb.hg (Classical.arbitrary B) 0 (Classical.arbitrary H))).trans
    (wb.hgG _ _ _)
  have hGε : 0 < G + ε := by linarith [wb.hε]
  have hθ0 : 0 ≤ G / (G + ε) := div_nonneg hG hGε.le
  have hθ1 : G / (G + ε) < 1 := (div_lt_one hGε).2 (by linarith [wb.hε])
  set a := (1 - G / (G + ε)) * φ with hadef
  have ha0 : 0 < a := mul_pos (by linarith) hφ
  have ha1 : a ≤ 1 := le_one_mul (by linarith) (by linarith) hφ.le hφ1
  have hk : κ gmin G ε Dt D = (1 - a) / (1 + a) := rfl
  rw [hk]
  exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem Zb_K (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] {x : H → ℝ} (hx : x ∈ Sx) :
    ∀ n (ω : ℕ → B), n ≠ 0 → LetacGeneral.Zb (Tw gW eW D) n ω x ∈ Kset (φK gmin ε Dt D) := by
  intro n
  induction n with
  | zero => intro ω h; exact absurd rfl h
  | succ n ih =>
    intro ω _
    show Tw gW eW D (ω 0) (LetacGeneral.Zb (Tw gW eW D) n (StationaryShares.shift ω) x) ∈ _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact maps_Sx wb _ hx
    · exact maps_Sx wb _ (K_sub (φK_pos wb).le (ih _ hn.ne'))

theorem Zb_mem (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] {x : H → ℝ}
    (hx : x ∈ Kset (φK gmin ε Dt D)) (n : ℕ) (ω : ℕ → B) :
    LetacGeneral.Zb (Tw gW eW D) n ω x ∈ Kset (φK gmin ε Dt D) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact hx
  · exact Zb_K wb (K_sub (φK_pos wb).le hx) n ω hn.ne'

theorem back_contract (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] {x y : H → ℝ}
    (hx : x ∈ Kset (φK gmin ε Dt D)) (hy : y ∈ Kset (φK gmin ε Dt D)) :
    ∀ n (ω : ℕ → B), Rb (LetacGeneral.Zb (Tw gW eW D) n ω x) (LetacGeneral.Zb (Tw gW eW D) n ω y)
      (1 + κ gmin G ε Dt D ^ n * (1 / φK gmin ε Dt D ^ 2 - 1)) := by
  intro n
  induction n with
  | zero =>
    intro ω
    have e : (1 : ℝ) + κ gmin G ε Dt D ^ 0 * (1 / φK gmin ε Dt D ^ 2 - 1) = 1 / φK gmin ε Dt D ^ 2 := by
      ring
    rw [e]
    exact StationaryShares.Rb_floor (φK_pos wb) hx.1 hy.1 hx.2 hy.2
  | succ n ih =>
    intro ω
    have hw := window_contract wb (ω 0) (Zb_mem wb hx n (StationaryShares.shift ω))
      (Zb_mem wb hy n (StationaryShares.shift ω)) (ih (StationaryShares.shift ω))
    convert hw using 1 <;> first | rfl | (unfold κ; ring)

/-- (iv) Stage 618's hypotheses for the window chain. -/
theorem contracting (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B] :
    LetacGeneral.Contracting (Tw gW eW D) (Kset (φK gmin ε Dt D)) (1 / φK gmin ε Dt D ^ 2 - 1)
      (κ gmin G ε Dt D) where
  closed := K_closed _
  maps := fun b x hx => maps_Sx wb b (K_sub (φK_pos wb).le hx)
  cont := fun b => (run_contOn wb b D).mono fun x hx => K_sub (φK_pos wb).le hx
  κ0 := (κ_bounds wb).1
  κ1 := (κ_bounds wb).2
  close := fun n ω x hx y hy => by
    have hZx := Zb_mem wb hx n ω
    have hZy := Zb_mem wb hy n ω
    have hpx : ∀ h, 0 < LetacGeneral.Zb (Tw gW eW D) n ω x h := fun h => (φK_pos wb).trans_le (hZx.1 h)
    have hpy : ∀ h, 0 < LetacGeneral.Zb (Tw gW eW D) n ω y h := fun h => (φK_pos wb).trans_le (hZy.1 h)
    have hc := fun h => close hpx hpy hZx.2 hZy.2 (back_contract wb hx hy n ω) h
    have hr : 0 ≤ (1 / φK gmin ε Dt D ^ 2 - 1) * κ gmin G ε Dt D ^ n := by
      have := (abs_nonneg _).trans (hc (Classical.arbitrary H))
      linarith
    rw [dist_pi_le_iff hr]
    intro h
    rw [Real.dist_eq]
    linarith [hc h]

/-! (v) Stationary law, uniqueness, convergence in law. -/

variable [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

omit [Nonempty H] in
theorem Tw_measurable (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s)) :
    Measurable (LetacGeneral.Ψ (Tw gW eW D)) := by
  have : ∀ s, Measurable fun p : B × (H → ℝ) => run gW eW p.1 s p.2 := by
    intro s
    induction s with
    | zero => exact measurable_snd
    | succ s ih =>
      have e : (fun p : B × (H → ℝ) => run gW eW p.1 (s + 1) p.2)
          = (fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s)) ∘ fun p => (p.1, run gW eW p.1 s p.2) := rfl
      rw [e]
      exact (hΦ s).comp (measurable_fst.prodMk ih)
  exact this D

/-- (v) The window chain has a stationary law. -/
theorem stationary (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B]
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Kset (φK gmin ε Dt D)) :
    (μ∞).map (LetacGeneral.Zlim (Tw gW eW D) x₀)
      = (ν.prod ((μ∞).map (LetacGeneral.Zlim (Tw gW eW D) x₀))).map (LetacGeneral.Ψ (Tw gW eW D)) :=
  LetacGeneral.stationary ν (contracting wb) (Tw_measurable hΦ) hx₀

/-- (v) It is the only stationary law of share vectors. -/
theorem unique (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B]
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Kset (φK gmin ε Dt D))
    {π' : Measure (H → ℝ)} [IsProbabilityMeasure π']
    (hst : π' = (ν.prod π').map (LetacGeneral.Ψ (Tw gW eW D))) (hsupp : ∀ᵐ y ∂π', y ∈ Kset (φK gmin ε Dt D)) :
    π' = (μ∞).map (LetacGeneral.Zlim (Tw gW eW D) x₀) :=
  LetacGeneral.unique ν (contracting wb) (Tw_measurable hΦ) hx₀ hst hsupp

/-- (v) Convergence in law from every start in `K` (and every share vector reaches `K` after one window). -/
theorem converge (wb : WBounds gW eW D gmin G ε Dt) [Nonempty B]
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Kset (φK gmin ε Dt D)) {x : H → ℝ} (hx : x ∈ Kset (φK gmin ε Dt D))
    (f : (H → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (LetacGeneral.X (Tw gW eW D) n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (LetacGeneral.Zlim (Tw gW eW D) x₀)))) :=
  LetacGeneral.converge ν (contracting wb) (Tw_measurable hΦ) hx₀ hx f

end WindowStationary

end

#print axioms WindowStationary.window_contract
#print axioms WindowStationary.contracting
#print axioms WindowStationary.stationary
#print axioms WindowStationary.unique
#print axioms WindowStationary.converge
