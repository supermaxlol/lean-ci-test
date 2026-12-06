import LogShock
import UndominatedRates

/-! Stage 850: unbounded log rewards on the infinite horizon with random shocks for ANY upper bound `R ≥ 1`
(closes Stage 746's open `R ≥ 2` item and both open blockers flagged in Stage 771 `UndominatedRates`).

In 708's price-impact model, consuming `κ W` and saving `z = (1 − κ) W` yields next wealth `ρ(s) · g(W, κ)` with
`g(W, κ) = z (2 − z)` and shock `0 < ρ(s) ≤ R` occurring with probability `p(s)`. Stage 746 proved optimality for
`R ≤ 1`, Stage 766 extended it to `R < 2`, Stage 762 showed that rates with `(1 − κ) W ≥ 2` yield `g ≤ 0` (making
log utility ill-posed), and Stage 771 showed that rates with `1 < (1 − κ) W < 2` are dominated by `1 − 1/W` while
leaving open (a) how to apply 739's fixed-action-set Banach theorem to the state-dependent undominated constraint
`κ ≥ 1 − 1/W` and (b) monotonicity of the optimal value function in wealth.

We resolve both blockers and prove the full infinite-horizon optimality theorem for EVERY `R ≥ 1` (including all
`R ≥ 2`):
(i)   State-dependent reparameterization on the fixed compact action interval `A = [0, 1]`: for `0 < ε ≤ 1 / (4 R)`,
      define `lo ε W = max ε (1 − 1/W)` and `κOf ε W u = (1 − clamp01 u) · lo ε W + clamp01 u · (1 − ε)`. As `u`
      ranges over `[0, 1]`, `κOf ε W u` sweeps out `[max ε (1 − 1/W), 1 − ε]` continuously in `(W, u)` and keeps
      `g(W, κ) ∈ (0, 1]`, so wealth stays in `(0, R]` and `StochasticInfinite.Hyp` holds (`HS_R`). Crucially, at
      `W > 1` the undominated boundary `κ = 1 − 1/W` is attained at `u = 0` rather than truncated away.
(ii)  `ustar_le_R`, `ustar_ge_R`: `ε`-free uniform bounds on `u* = vstar (HS_R ...)` (using the feasible uniform rate
      `κ = 1 − 1/(2 R)` for the lower bound and retaining `Lr p ρ` without assuming `Lr ≤ 0`).
(iii) `bell_undom_all`: for `ε` small (`eps_exists_R`, `0 < β < 1`), the Bellman inequality holds for EVERY
      undominated rate `κ ∈ (0, 1)` with `(1 − κ) W ≤ 1`.
(iv)  `policy_optimal_undom`, `greedy_value_R`: every undominated history-dependent policy whose expected discounted
      log utility `LogShock.JL` converges has limit at most `VR(W₀) = u*(W₀) + log W₀ / (1 − β)` (using the finite
      upper envelope `EL ≤ βⁿ log R → 0`), and the greedy stationary policy of the reparameterized problem is
      undominated and attains `VR(W₀)` for every `W₀ ∈ (0, R]`.
(v)   `V_strictMono`, `V_mono`: `VR` is strictly increasing in wealth `W ∈ (0, R]`, proved directly by matching the
      first-period saving `z₁ = (1 − κ₁) W₁` of the greedy policy from `W₁` at any larger wealth `W₂ > W₁`, keeping
      all continuation wealths identical while strictly increasing date-0 consumption `W₂ − z₁ > W₁ − z₁`.
(vi)  `bell_V_dominated_lt`, `bell_all_R`, `policy_optimal_all_R`, `optimal_stationary_policy_unbounded_R`: combining
      `V_mono`, `bell_undom_all`, and `UndominatedRates.dominated` shows that every dominated well-posed rate
      `1 < (1 − κ) W < 2` strictly fails the Bellman equation, so no history-dependent policy on the maximal
      well-posed domain `{κ ∈ (0, 1) | (1 − κ) W < 2}` can beat the undominated greedy stationary policy.

Only 708's price-impact model with `0 < β < 1` and finitely many positive shocks `0 < ρ(s) ≤ R` (`R ≥ 1`). Rates
with `(1 − κ) W ≥ 2` remain ill-posed (`g ≤ 0`, Stage 762). -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace LogShockUnboundedR
open LogInfinite (g r0)
open LogShock (Lr JU JL EL ET JL_succ)
open StochasticInfinite (Hyp vstar bell le_bell greedy J Ev obj greedy_tendsto)

variable {Sx : Type*} [Fintype Sx]

/-- State space: wealth in `(0, R]`. -/
abbrev XR (R : ℝ) := {W : ℝ // W ∈ Ioc (0 : ℝ) R}

/-- Shock primitives with arbitrary finite upper bound `R ≥ 1`. -/
structure ShockR (R : ℝ) (p ρ : Sx → ℝ) : Prop where
  hR : 1 ≤ R
  hp0 : ∀ s, 0 ≤ p s
  hp1 : ∑ s, p s = 1
  hρ0 : ∀ s, 0 < ρ s
  hρR : ∀ s, ρ s ≤ R

variable {R : ℝ} {p ρ : Sx → ℝ}

lemma shock_nonempty (S : ShockR R p ρ) : (Finset.univ : Finset Sx).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := S.hp1
  rw [h] at h1
  norm_num at h1

lemma exists_rho_lb (S : ShockR R p ρ) : ∃ ρl : ℝ, 0 < ρl ∧ ∀ s, ρl ≤ ρ s := by
  have hne := shock_nonempty S
  refine ⟨Finset.univ.inf' hne ρ, ?_, fun s => Finset.inf'_le ρ (Finset.mem_univ s)⟩
  rw [Finset.lt_inf'_iff]
  exact fun s _ => S.hρ0 s

lemma g_mem_all {W κ : ℝ} (hW : 0 < W) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * W < 2) :
    g W κ ∈ Ioc (0 : ℝ) 1 := by
  have hz0 : 0 < (1 - κ) * W := mul_pos (by linarith [hκ.2]) hW
  unfold g
  exact ⟨mul_pos hz0 (by linarith), by nlinarith [sq_nonneg ((1 - κ) * W - 1)]⟩

lemma next_mem_all (S : ShockR R p ρ) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hz : (1 - κ) * W < 2) (s : Sx) : ρ s * g W κ ∈ Ioc (0 : ℝ) R := by
  have hg := g_mem_all hW.1 hκ hz
  exact ⟨mul_pos (S.hρ0 s) hg.1, by nlinarith [S.hρ0 s, S.hρR s, hg.1, hg.2]⟩

lemma next_mem_undom (S : ShockR R p ρ) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hz : (1 - κ) * W ≤ 1) (s : Sx) : ρ s * g W κ ∈ Ioc (0 : ℝ) R :=
  (UndominatedRates.invariant S.hR hW hκ hz ⟨S.hρ0 s, S.hρR s⟩).2

lemma log_step_all {β W κ : ℝ} (hW : 0 < W) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * W < 2)
    (hβ1 : β < 1) :
    Real.log (κ * W) = r0 β W κ + (Real.log W - β * Real.log (g W κ)) / (1 - β) := by
  have h1k : 0 < 1 - κ := by linarith [hκ.2]
  have h2z : 0 < 2 - (1 - κ) * W := by linarith
  have hz0 : 0 < (1 - κ) * W := mul_pos h1k hW
  have hg : Real.log (g W κ) = Real.log (1 - κ) + Real.log W + Real.log (2 - (1 - κ) * W) := by
    unfold g
    rw [Real.log_mul hz0.ne' h2z.ne', Real.log_mul h1k.ne' hW.ne']
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold r0
  rw [Real.log_mul hκ.1.ne' hW.ne', hg]
  field_simp [h1]
  ring

/-! ### (i) Fixed-interval reparameterization of the state-dependent undominated set -/

def clamp01 (u : ℝ) : ℝ := max 0 (min u 1)

lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_id {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  unfold clamp01
  rw [min_eq_left hu.2, max_eq_right hu.1]

lemma clamp01_cont : Continuous clamp01 := by
  unfold clamp01; fun_prop

/-- State-dependent lower endpoint `max ε (1 − 1/W)` of the truncated undominated interval. -/
def lo (ε W : ℝ) : ℝ := max ε (1 - 1 / W)

/-- Affine map sending `u ∈ [0, 1]` onto `[max ε (1 − 1/W), 1 − ε]`. -/
def κOf (ε W u : ℝ) : ℝ := (1 - clamp01 u) * lo ε W + clamp01 u * (1 - ε)

lemma lo_lt_hi {R ε W : ℝ} (hR : 1 ≤ R) (hεR : ε ≤ 1 / (4 * R)) (hW : W ∈ Ioc (0 : ℝ) R) :
    lo ε W < 1 - ε := by
  have hR0 : 0 < R := by linarith
  have h4R : 0 < 4 * R := by linarith
  have h1W : 1 / R ≤ 1 / W := one_div_le_one_div_of_le hW.1 hW.2
  have hε_lt_invR : ε < 1 / R := by
    have h1 : 1 / (4 * R) < 1 / R := by
      rw [div_lt_div_iff₀ h4R hR0]
      linarith
    linarith
  have hε_half : ε < 1 / 2 := by
    have : 1 / (4 * R) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h4R (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  unfold lo
  exact max_lt (by linarith) (by linarith)

lemma κOf_mem {R ε W : ℝ} (hR : 1 ≤ R) (hεR : ε ≤ 1 / (4 * R)) (hW : W ∈ Ioc (0 : ℝ) R) (u : ℝ) :
    κOf ε W u ∈ Icc (lo ε W) (1 - ε) := by
  have hlt := (lo_lt_hi hR hεR hW).le
  have hc := clamp01_mem u
  unfold κOf
  constructor <;> nlinarith [hc.1, hc.2, hlt]

lemma κOf_undom {R ε W : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hεR : ε ≤ 1 / (4 * R))
    (hW : W ∈ Ioc (0 : ℝ) R) (u : ℝ) :
    κOf ε W u ∈ Icc ε (1 - ε) ∧ κOf ε W u ∈ Ioo (0 : ℝ) 1 ∧ (1 - κOf ε W u) * W ≤ 1 := by
  have hm := κOf_mem hR hεR hW u
  have hε_le : ε ≤ κOf ε W u := (le_max_left _ _).trans hm.1
  have h1W_le : 1 - 1 / W ≤ κOf ε W u := (le_max_right _ _).trans hm.1
  have hIoo : κOf ε W u ∈ Ioo (0 : ℝ) 1 := ⟨hε0.trans_le hε_le, by linarith [hm.2]⟩
  have hz : (1 - κOf ε W u) * W ≤ 1 := by
    have h1 : 1 - κOf ε W u ≤ 1 / W := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hW.1.le
    rwa [one_div_mul_cancel hW.1.ne'] at h2
  exact ⟨⟨hε_le, hm.2⟩, hIoo, hz⟩

lemma κOf_surj {R ε W κ : ℝ} (hR : 1 ≤ R) (hεR : ε ≤ 1 / (4 * R)) (hW : W ∈ Ioc (0 : ℝ) R)
    (hκ : κ ∈ Icc (lo ε W) (1 - ε)) :
    ∃ u ∈ Icc (0 : ℝ) 1, κOf ε W u = κ := by
  have hpos : 0 < (1 - ε) - lo ε W := sub_pos.2 (lo_lt_hi hR hεR hW)
  refine ⟨(κ - lo ε W) / ((1 - ε) - lo ε W), ?_, ?_⟩
  · constructor
    · exact div_nonneg (sub_nonneg.2 hκ.1) hpos.le
    · rw [div_le_one hpos]; linarith [hκ.2]
  · have hu : (κ - lo ε W) / ((1 - ε) - lo ε W) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hκ.1) hpos.le, (div_le_one hpos).2 (by linarith [hκ.2])⟩
    unfold κOf
    rw [clamp01_id hu]
    field_simp [hpos.ne']
    ring

lemma κ_mid_mem {R ε W : ℝ} (hR : 1 ≤ R) (hεR : ε ≤ 1 / (4 * R)) (hW : W ∈ Ioc (0 : ℝ) R) :
    1 - 1 / (2 * R) ∈ Icc (lo ε W) (1 - ε) := by
  have hR0 : 0 < R := by linarith
  have h2R : 0 < 2 * R := by linarith
  have h4R : 0 < 4 * R := by linarith
  have h1 : 1 / (4 * R) ≤ 1 / (2 * R) := by
    rw [div_le_div_iff₀ h4R h2R]; linarith
  have h2 : 1 / (2 * R) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2R (by norm_num : (0 : ℝ) < 2)]; linarith
  have h3 : 1 / (2 * R) ≤ 1 / R := by
    rw [div_le_div_iff₀ h2R hR0]; linarith
  have h4 : 1 / R ≤ 1 / W := one_div_le_one_div_of_le hW.1 hW.2
  refine ⟨max_le ?_ ?_, by linarith⟩
  · linarith
  · linarith

variable {β ε : ℝ}

/-- Transformed reward on `XR R × ℝ` using the reparameterized action `κOf`. -/
def rsR (β ε L : ℝ) (x : XR R) (u : ℝ) : ℝ := r0 β x.1 (κOf ε x.1 u) + β / (1 - β) * L

/-- Shocked wealth transition on `XR R × ℝ` using `κOf`. -/
def fsR (S : ShockR R p ρ) (hε0 : 0 < ε) (hεR : ε ≤ 1 / (4 * R)) (x : XR R) (u : ℝ) (s : Sx) :
    XR R :=
  ⟨ρ s * g x.1 (κOf ε x.1 u),
    next_mem_undom S x.2 (κOf_undom S.hR hε0 hεR x.2 u).2.1 (κOf_undom S.hR hε0 hεR x.2 u).2.2 s⟩

lemma r0_le_R {W κ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hW : 0 < W) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hz : (1 - κ) * W ≤ 1) : r0 β W κ ≤ β / (1 - β) * Real.log 2 := by
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
  have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
  have a3 : Real.log (2 - (1 - κ) * W) ≤ Real.log 2 :=
    (UndominatedRates.factor_bounds hW hκ hz).2
  unfold r0
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc]

lemma r0_abs_R {W κ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hW : 0 < W)
    (hκI : κ ∈ Icc ε (1 - ε)) (hz : (1 - κ) * W ≤ 1) :
    |r0 β W κ| ≤ -Real.log ε + β / (1 - β) * (-Real.log ε + Real.log 2) := by
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := ⟨hε0.trans_le hκI.1, by linarith [hκI.2]⟩
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have b1 : Real.log ε ≤ Real.log κ := Real.log_le_log hε0 hκI.1
  have b2 : Real.log ε ≤ Real.log (1 - κ) := Real.log_le_log hε0 (by linarith [hκI.2])
  have b3 : 0 ≤ Real.log (2 - (1 - κ) * W) := (UndominatedRates.factor_bounds hW hκ hz).1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (by linarith)
  have up := r0_le_R hβ0 hβ1 hW hκ hz
  have lo_r : Real.log ε + β / (1 - β) * Real.log ε ≤ r0 β W κ := by
    unfold r0
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add b2 b3) hc]
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hc hl2]
  · nlinarith [mul_nonneg hc hl2, mul_nonneg hc (neg_nonneg.2 hle)]

/-- (i) 739's hypotheses for the reparameterized, truncated, shocked problem on `(0, R]`. -/
theorem HS_R (S : ShockR R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hεR : ε ≤ 1 / (4 * R)) :
    Hyp (Icc (0 : ℝ) 1) (rsR β ε (Lr p ρ)) (fsR S hε0 hεR) p β
      (-Real.log ε + β / (1 - β) * (-Real.log ε + Real.log 2) + β / (1 - β) * |Lr p ρ|) := by
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have h4R : 0 < 4 * R := by linarith [S.hR]
  have hεhalf : ε ≤ 1 / 2 := by
    have : 1 / (4 * R) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h4R (by norm_num : (0 : ℝ) < 2)]; linarith [S.hR]
    linarith
  have hW : Continuous fun q : XR R × ℝ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hlo : Continuous fun q : XR R × ℝ => lo ε q.1.1 := by
    unfold lo
    exact continuous_const.max (continuous_const.sub (continuous_const.div hW fun q => q.1.2.1.ne'))
  have hC : Continuous fun q : XR R × ℝ => clamp01 q.2 := clamp01_cont.comp continuous_snd
  have hK : Continuous fun q : XR R × ℝ => κOf ε q.1.1 q.2 := by
    unfold κOf
    exact ((continuous_const.sub hC).mul hlo).add (hC.mul continuous_const)
  refine ⟨isCompact_Icc, ⟨0, ⟨le_rfl, zero_le_one⟩⟩, ?_, fun s => ?_, fun x u => ?_, S.hp0, S.hp1, hβ0, hβ1⟩
  · show Continuous fun q : XR R × ℝ => r0 β q.1.1 (κOf ε q.1.1 q.2) + β / (1 - β) * Lr p ρ
    unfold r0
    have hκ_ne : ∀ q : XR R × ℝ, κOf ε q.1.1 q.2 ≠ 0 := fun q =>
      (κOf_undom S.hR hε0 hεR q.1.2 q.2).2.1.1.ne'
    have h1κ_ne : ∀ q : XR R × ℝ, 1 - κOf ε q.1.1 q.2 ≠ 0 := fun q => by
      linarith [(κOf_undom S.hR hε0 hεR q.1.2 q.2).2.1.2]
    have h2z_ne : ∀ q : XR R × ℝ, 2 - (1 - κOf ε q.1.1 q.2) * q.1.1 ≠ 0 := fun q => by
      linarith [(κOf_undom S.hR hε0 hεR q.1.2 q.2).2.2]
    exact ((hK.log hκ_ne).add (continuous_const.mul
      (((continuous_const.sub hK).log h1κ_ne).add
        ((continuous_const.sub ((continuous_const.sub hK).mul hW)).log h2z_ne)))).add continuous_const
  · show Continuous fun q : XR R × ℝ => fsR S hε0 hεR q.1 q.2 s
    unfold fsR g
    exact Continuous.subtype_mk (continuous_const.mul (((continuous_const.sub hK).mul hW).mul
      (continuous_const.sub ((continuous_const.sub hK).mul hW)))) _
  · unfold rsR
    have hu := κOf_undom S.hR hε0 hεR x.2 u
    have h1 := r0_abs_R hβ0 hβ1 hε0 hεhalf x.2.1 hu.1 hu.2.2
    have h2 : |β / (1 - β) * Lr p ρ| = β / (1 - β) * |Lr p ρ| := by
      rw [abs_mul, abs_of_nonneg hc]
    calc |r0 β x.1 (κOf ε x.1 u) + β / (1 - β) * Lr p ρ|
        ≤ |r0 β x.1 (κOf ε x.1 u)| + |β / (1 - β) * Lr p ρ| := abs_add_le _ _
      _ ≤ _ := by rw [h2]; linarith

/-! ### (ii) `ε`-independent bounds on `u*` -/

/-- Lower benchmark reward at the uniform undominated rate `κ = 1 − 1/(2 R)`. -/
def RhR (β R : ℝ) : ℝ := Real.log (1 / 2) + β / (1 - β) * Real.log (1 / (2 * R))

section bounds
variable (S : ShockR R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hεR : ε ≤ 1 / (4 * R))

lemma vbdd_R : BddAbove (range fun x => vstar (HS_R S hβ0 hβ1 hε0 hεR) x) ∧
    BddBelow (range fun x => vstar (HS_R S hβ0 hβ1 hε0 hεR) x) := by
  set v := vstar (HS_R S hβ0 hβ1 hε0 hεR)
  have hb : ∀ x, |v x| ≤ ‖v‖ := fun x => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x
  exact ⟨⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hb x)⟩,
    ⟨-‖v‖, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (v x), hb x]⟩⟩

/-- (ii) Upper bound on `u*`, independent of `ε`. -/
theorem ustar_le_R (x : XR R) :
    vstar (HS_R S hβ0 hβ1 hε0 hεR) x ≤ (β / (1 - β) * (Real.log 2 + Lr p ρ)) / (1 - β) := by
  set Hy := HS_R S hβ0 hβ1 hε0 hεR
  set sp := ⨆ y, vstar Hy y
  have hB := (vbdd_R S hβ0 hβ1 hε0 hεR).1
  have step : ∀ y, vstar Hy y ≤ β / (1 - β) * (Real.log 2 + Lr p ρ) + β * sp := fun y => by
    rw [bell Hy y]
    apply csSup_le (Hy.hne.image _)
    rintro _ ⟨a, -, rfl⟩
    have hE : Ev (fsR S hε0 hεR) p (vstar Hy) y a ≤ sp := by
      unfold Ev
      calc ∑ s, p s * vstar Hy (fsR S hε0 hεR y a s) ≤ ∑ s, p s * sp :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_ciSup hB _) (S.hp0 s)
        _ = sp := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hE hβ0
    have hu := κOf_undom S.hR hε0 hεR y.2 a
    have hr0 := r0_le_R hβ0 hβ1 y.2.1 hu.2.1 hu.2.2
    have e : rsR β ε (Lr p ρ) y a = r0 β y.1 (κOf ε y.1 a) + β / (1 - β) * Lr p ρ := rfl
    have hmuladd : β / (1 - β) * (Real.log 2 + Lr p ρ) =
        β / (1 - β) * Real.log 2 + β / (1 - β) * Lr p ρ := by ring
    unfold obj
    rw [e]
    linarith
  have : Nonempty (XR R) := ⟨⟨1, by norm_num, S.hR⟩⟩
  have hs : sp ≤ β / (1 - β) * (Real.log 2 + Lr p ρ) + β * sp := ciSup_le step
  have h1 : 0 < 1 - β := by linarith
  have hs' : sp ≤ (β / (1 - β) * (Real.log 2 + Lr p ρ)) / (1 - β) := by
    rw [le_div_iff₀ h1]; linarith
  exact (le_ciSup hB x).trans hs'

/-- (ii) Lower bound on `u*`, independent of `ε`. -/
theorem ustar_ge_R (x : XR R) :
    (RhR β R + β / (1 - β) * Lr p ρ) / (1 - β) ≤ vstar (HS_R S hβ0 hβ1 hε0 hεR) x := by
  set Hy := HS_R S hβ0 hβ1 hε0 hεR
  set i := ⨅ y, vstar Hy y
  have hB := (vbdd_R S hβ0 hβ1 hε0 hεR).2
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have h2R : 0 < 2 * R := by linarith [S.hR]
  have step : ∀ y, RhR β R + β / (1 - β) * Lr p ρ + β * i ≤ vstar Hy y := fun y => by
    obtain ⟨u, hu, hκeq⟩ := κOf_surj S.hR hεR y.2 (κ_mid_mem S.hR hεR y.2)
    have h1 := le_bell Hy y hu
    have hE : i ≤ Ev (fsR S hε0 hεR) p (vstar Hy) y u := by
      unfold Ev
      calc i = ∑ s, p s * i := by rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ciInf_le hB _) (S.hp0 s)
    have h2 := mul_le_mul_of_nonneg_left hE hβ0
    have h3 : RhR β R ≤ r0 β y.1 (κOf ε y.1 u) := by
      rw [hκeq]
      unfold r0 RhR
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * R) := by
        have : 1 / (2 * R) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2R (by norm_num : (0 : ℝ) < 2)]; linarith [S.hR]
        linarith
      have hlog1 : Real.log (1 / 2) ≤ Real.log (1 - 1 / (2 * R)) :=
        Real.log_le_log (by norm_num) hhalf
      have h1sub : 1 - (1 - 1 / (2 * R)) = 1 / (2 * R) := by ring
      have hz_le : (1 / (2 * R)) * y.1 ≤ 1 := by
        have : y.1 / (2 * R) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2R (by norm_num : (0 : ℝ) < 2)]; linarith [y.2.2]
        have heq : (1 / (2 * R)) * y.1 = y.1 / (2 * R) := by ring
        linarith
      have hlog2 : 0 ≤ Real.log (2 - (1 / (2 * R)) * y.1) := Real.log_nonneg (by linarith)
      rw [h1sub]
      nlinarith [mul_nonneg hc hlog2]
    have e : rsR β ε (Lr p ρ) y u = r0 β y.1 (κOf ε y.1 u) + β / (1 - β) * Lr p ρ := rfl
    rw [e] at h1
    linarith
  have : Nonempty (XR R) := ⟨⟨1, by norm_num, S.hR⟩⟩
  have hi : RhR β R + β / (1 - β) * Lr p ρ + β * i ≤ i := le_ciInf step
  have h1 : 0 < 1 - β := by linarith
  have hi' : (RhR β R + β / (1 - β) * Lr p ρ) / (1 - β) ≤ i := by
    rw [div_le_iff₀ h1]; linarith
  exact hi'.trans (ciInf_le hB x)

end bounds

/-! ### (iii) Non-binding truncation on all undominated rates -/

/-- Threshold that `log ε` and `(β/(1 − β)) log ε` must beat so truncation does not bind. -/
def KcR (β R L : ℝ) : ℝ :=
  (RhR β R + β / (1 - β) * L) / (1 - β)
    - β * ((β / (1 - β) * (Real.log 2 + L)) / (1 - β))
    - β / (1 - β) * Real.log 2
    - β / (1 - β) * L

structure SmallR (β R L ε : ℝ) : Prop where
  pos : 0 < ε
  bound : ε ≤ 1 / (4 * R)
  lo : Real.log ε < KcR β R L
  hi : β / (1 - β) * Real.log ε < KcR β R L

theorem eps_exists_R (hR : 1 ≤ R) (hβ0 : 0 < β) (hβ1 : β < 1) (L : ℝ) :
    ∃ ε, SmallR β R L ε := by
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have h4R : 0 < 4 * R := by linarith
  set K := min (KcR β R L) (KcR β R L / (β / (1 - β))) - 1 with hK
  refine ⟨min (1 / (4 * R)) (Real.exp K),
    lt_min (one_div_pos.2 h4R) (Real.exp_pos _), min_le_left _ _, ?_, ?_⟩ <;>
  · have hl : Real.log (min (1 / (4 * R)) (Real.exp K)) ≤ K := by
      calc Real.log (min (1 / (4 * R)) (Real.exp K)) ≤ Real.log (Real.exp K) :=
            Real.log_le_log (lt_min (one_div_pos.2 h4R) (Real.exp_pos _)) (min_le_right _ _)
        _ = K := Real.log_exp K
    first
    | (have := min_le_left (KcR β R L) (KcR β R L / (β / (1 - β))); linarith [hK])
    | (have h2 := min_le_right (KcR β R L) (KcR β R L / (β / (1 - β)))
       have h3 : Real.log (min (1 / (4 * R)) (Real.exp K)) < KcR β R L / (β / (1 - β)) := by
         linarith [hK]
       have := mul_lt_mul_of_pos_left h3 hc
       rwa [mul_div_cancel₀ _ hc.ne'] at this)

/-- (iii) The truncation does not bind on ANY undominated rate `(1 − κ) W ≤ 1`. -/
theorem bell_undom_all (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    (x : XR R) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * x.1 ≤ 1) :
    r0 β x.1 κ + β / (1 - β) * Lr p ρ +
      β * ∑ s, p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)
        ⟨ρ s * g x.1 κ, next_mem_undom S x.2 hκ hz s⟩ ≤
      vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) x := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  by_cases hA : κ ∈ Icc (lo ε x.1) (1 - ε)
  · obtain ⟨u, hu, hκeq⟩ := κOf_surj S.hR hS.bound x.2 hA
    have hlb := le_bell Hy x hu
    have e1 : rsR β ε (Lr p ρ) x u = r0 β x.1 κ + β / (1 - β) * Lr p ρ := by
      unfold rsR; rw [hκeq]
    have e2 : Ev (fsR S hS.pos hS.bound) p (vstar Hy) x u =
        ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem_undom S x.2 hκ hz s⟩ := by
      unfold Ev fsR
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      congr 1
      exact Subtype.ext (by simp only [hκeq])
    rw [e1, e2] at hlb
    exact hlb
  · have hE : ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem_undom S x.2 hκ hz s⟩ ≤
        (β / (1 - β) * (Real.log 2 + Lr p ρ)) / (1 - β) := by
      calc _ ≤ ∑ s, p s * ((β / (1 - β) * (Real.log 2 + Lr p ρ)) / (1 - β)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ustar_le_R S hβ0.le hβ1 hS.pos hS.bound _) (S.hp0 s)
        _ = _ := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have hU := mul_le_mul_of_nonneg_left hE hβ0.le
    have hL := ustar_ge_R S hβ0.le hβ1 hS.pos hS.bound x
    have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
    have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
    have a3 : Real.log (2 - (1 - κ) * x.1) ≤ Real.log 2 :=
      (UndominatedRates.factor_bounds x.2.1 hκ hz).2
    have h1W : 1 - 1 / x.1 ≤ κ := by
      have h1 : 1 - κ ≤ 1 / x.1 := (le_div_iff₀ x.2.1).2 hz
      linarith
    have hr : r0 β x.1 κ < KcR β R (Lr p ρ) + β / (1 - β) * Real.log 2 := by
      unfold r0
      simp only [Set.mem_Icc, not_and_or, not_le] at hA
      rcases hA with h | h
      · have hlt_ε : κ < ε := by
          unfold lo at h
          rcases max_choice ε (1 - 1 / x.1) with hm | hm <;> (rw [hm] at h; linarith)
        have : Real.log κ < Real.log ε := Real.log_lt_log hκ.1 hlt_ε
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc.le, hS.lo]
      · have : Real.log (1 - κ) < Real.log ε := Real.log_lt_log (by linarith [hκ.2]) (by linarith)
        nlinarith [mul_lt_mul_of_pos_left this hc, mul_le_mul_of_nonneg_left a3 hc.le, hS.hi]
    unfold KcR at hr
    linarith

/-! ### (iv) Admissible policies, optimality on undominated policies, and the greedy value -/

/-- Undominated history-dependent policies on `(0, R]`. -/
def AdmUndom (R : ℝ) (τ : List Sx → ℝ → ℝ) : Prop :=
  ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Ioo (0 : ℝ) 1 ∧ (1 - τ h W) * W ≤ 1

/-- Maximal well-posed history-dependent policies on `(0, R]` (including dominated rates `1 < (1 − κ) W < 2`). -/
def AdmAll (R : ℝ) (τ : List Sx → ℝ → ℝ) : Prop :=
  ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Ioo (0 : ℝ) 1 ∧ (1 - τ h W) * W < 2

omit [Fintype Sx] in
lemma AdmUndom.toAll {τ : List Sx → ℝ → ℝ} (hτ : AdmUndom R τ) : AdmAll R τ :=
  fun h W hW => ⟨(hτ h W hW).1, by linarith [(hτ h W hW).2]⟩

/-- The value function of the original log problem on `(0, R]`. -/
def VR (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε) (W0 : XR R) :
    ℝ :=
  vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) W0 + Real.log W0.1 / (1 - β)

theorem JL_eq_all (S : ShockR R p ρ) (hβ1 : β < 1) (n : ℕ) :
    ∀ τ, AdmAll R τ → ∀ W, W ∈ Ioc (0 : ℝ) R →
      JL β p ρ n τ W = JU β (Lr p ρ) p ρ n τ W + (Real.log W - EL β p ρ n τ W) / (1 - β) := by
  induction n with
  | zero => intro τ _ W _; simp [JL, JU, EL]
  | succ n ih =>
    intro τ hτ W hW
    obtain ⟨hk, hz⟩ := hτ [] W hW
    have hg := g_mem_all hW.1 hk hz
    set G := g W (τ [] W)
    have e : ∀ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (p s * Real.log (ρ s) + p s * Real.log G - p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) /
          (1 - β) := fun s => by
      rw [ih _ (fun h W' hW' => hτ _ W' hW') _ (next_mem_all S hW hk hz s),
        Real.log_mul (S.hρ0 s).ne' hg.1.ne']
      ring
    have hsum : ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (Lr p ρ + Real.log G - ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) / (1 - β) := by
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, S.hp1, one_mul]
      rfl
    have hls := log_step_all (β := β) hW.1 hk hz hβ1
    have h1 : (1 - β) ≠ 0 := by linarith
    simp only [JL, JU, EL]
    rw [hsum, hls]
    field_simp [h1]
    ring

theorem ET_le_EL_all (S : ShockR R p ρ) (hβ0 : 0 ≤ β) (n : ℕ) :
    ∀ τ, AdmAll R τ → ∀ W, W ∈ Ioc (0 : ℝ) R →
      ET β p ρ n τ W ≤ EL β p ρ n τ W ∧ EL β p ρ n τ W ≤ β ^ n * Real.log R := by
  induction n with
  | zero =>
    intro τ hτ W hW
    obtain ⟨hk, _⟩ := hτ [] W hW
    simp only [ET, EL, pow_zero, one_mul]
    exact ⟨Real.log_le_log (mul_pos hk.1 hW.1) (by nlinarith [hk.2, hW.1]),
      Real.log_le_log hW.1 hW.2⟩
  | succ n ih =>
    intro τ hτ W hW
    obtain ⟨hk, hz⟩ := hτ [] W hW
    have hs := fun s =>
      ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _ (next_mem_all S hW hk hz s)
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hs s).1 (S.hp0 s)) hβ0, ?_⟩
    simp only [EL]
    calc β * ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))
        ≤ β * ∑ s, p s * (β ^ n * Real.log R) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hs s).2 (S.hp0 s)) hβ0
      _ = β * (β ^ n * Real.log R) := by rw [← Finset.sum_mul, S.hp1, one_mul]
      _ = β ^ (n + 1) * Real.log R := by rw [pow_succ]; ring

theorem JU_le_undom (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    (n : ℕ) :
    ∀ τ, AdmUndom R τ → ∀ W (hW : W ∈ Ioc (0 : ℝ) R),
      JU β (Lr p ρ) p ρ n τ W ≤ vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) ⟨W, hW⟩ +
        β ^ n * ‖vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)‖ := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  induction n with
  | zero =>
    intro τ _ W hW
    have hnorm := (vstar Hy).norm_coe_le_norm ⟨W, hW⟩
    rw [Real.norm_eq_abs] at hnorm
    simp only [JU, pow_zero, one_mul]; linarith [neg_abs_le (vstar Hy ⟨W, hW⟩)]
  | succ n ih =>
    intro τ hτ W hW
    obtain ⟨hk, hz⟩ := hτ [] W hW
    have hE : ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) ≤
        ∑ s, p s * vstar Hy ⟨ρ s * g W (τ [] W), next_mem_undom S hW hk hz s⟩ +
          β ^ n * ‖vstar Hy‖ := by
      calc _ ≤ ∑ s, p s * (vstar Hy ⟨ρ s * g W (τ [] W), next_mem_undom S hW hk hz s⟩ +
              β ^ n * ‖vstar Hy‖) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ih _ (fun h W' hW' => hτ _ W' hW') _ _) (S.hp0 s)
        _ = _ := by rw [Finset.sum_congr rfl fun s _ => mul_add (p s) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, S.hp1, one_mul]
    have h1 := bell_undom_all S hβ0 hβ1 hS ⟨W, hW⟩ hk hz
    have h2 := mul_le_mul_of_nonneg_left hE hβ0.le
    simp only [JU]
    rw [pow_succ]
    nlinarith

/-- (iv) No undominated history-dependent policy whose expected log utility converges beats `VR`. -/
theorem policy_optimal_undom (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hS : SmallR β R (Lr p ρ) ε) {τ : List Sx → ℝ → ℝ} (hτ : AdmUndom R τ) (W0 : XR R) {U : ℝ}
    (hU : Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 U)) : U ≤ VR S hβ0 hβ1 hS W0 := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  have hET : Tendsto (fun n => ET β p ρ n τ W0.1) atTop (𝓝 0) := by
    have hdiff := (hU.comp (tendsto_add_atTop_nat 1)).sub hU
    simp only [sub_self] at hdiff
    refine hdiff.congr fun n => ?_
    simp only [Function.comp, JL_succ n τ W0.1]; ring
  have hRlim : Tendsto (fun n : ℕ => β ^ n * Real.log R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log R)
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hET hRlim
      (fun n => (ET_le_EL_all S hβ0.le n τ hτ.toAll W0.1 W0.2).1)
      (fun n => (ET_le_EL_all S hβ0.le n τ hτ.toAll W0.1 W0.2).2)
  have hb : ∀ n, JL β p ρ n τ W0.1 ≤
      vstar Hy W0 + β ^ n * ‖vstar Hy‖ + (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β) := fun n => by
    rw [JL_eq_all S hβ1 n τ hτ.toAll W0.1 W0.2]
    have := JU_le_undom S hβ0 hβ1 hS n τ hτ W0.1 W0.2
    linarith
  have hlim : Tendsto (fun n => vstar Hy W0 + β ^ n * ‖vstar Hy‖ +
      (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β)) atTop
      (𝓝 (vstar Hy W0 + 0 * ‖vstar Hy‖ + (Real.log W0.1 - 0) / (1 - β))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const _)).add
      ((tendsto_const_nhds.sub hEL).div_const _)
  simp only [zero_mul, add_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hU hlim hb

lemma JU_eq_J_R (S : ShockR R p ρ) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1) (hε0 : 0 < ε)
    (hεR : ε ≤ 1 / (4 * R)) {σ : XR R → ℝ} (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ, (∀ h (x : XR R), τ h x.1 = κOf ε x.1 (σ x)) → ∀ x : XR R,
      JU β (Lr p ρ) p ρ n τ x.1 =
        J (rsR β ε (Lr p ρ)) (fsR S hε0 hεR) p β n (fun _ => σ) x := by
  induction n with
  | zero => intro τ _ x; rfl
  | succ n ih =>
    intro τ hτ x
    have e0 : τ [] x.1 = κOf ε x.1 (σ x) := hτ [] x
    show r0 β x.1 (τ [] x.1) + β / (1 - β) * Lr p ρ +
        β * ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g x.1 (τ [] x.1)) =
      rsR β ε (Lr p ρ) x (σ x) +
        β * ∑ s, p s * J (rsR β ε (Lr p ρ)) (fsR S hε0 hεR) p β n (fun _ => σ)
          (fsR S hε0 hεR x (σ x) s)
    have e1 : rsR β ε (Lr p ρ) x (σ x) = r0 β x.1 (κOf ε x.1 (σ x)) + β / (1 - β) * Lr p ρ := rfl
    rw [e0, e1]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (fun h => τ (h ++ [s])) (fun h y => hτ _ y)]
    rfl

lemma EL_lower_R (S : ShockR R p ρ) (hβ0 : 0 ≤ β) {ρl : ℝ} (hρl0 : 0 < ρl) (hρl : ∀ s, ρl ≤ ρ s)
    (hε0 : 0 < ε) (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ,
      (∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc ε (1 - ε) ∧ (1 - τ h W) * W ≤ 1) →
      ∀ W, W ∈ Ioc (0 : ℝ) R →
        β ^ n * (n * Real.log (ε * ρl) + Real.log W) ≤ EL β p ρ n τ W := by
  induction n with
  | zero => intro τ _ W _; simp [EL]
  | succ n ih =>
    intro τ hτ W hW
    obtain ⟨hk, hz⟩ := hτ [] W hW
    have hk' : τ [] W ∈ Ioo (0 : ℝ) 1 := ⟨hε0.trans_le hk.1, by linarith [hk.2]⟩
    have hz0 : 0 < (1 - τ [] W) * W := mul_pos (by linarith [hk'.2]) hW.1
    have hlow : ∀ s, ε * ρl * W ≤ ρ s * g W (τ [] W) := fun s => by
      have h2 : ε * W ≤ (1 - τ [] W) * W :=
        mul_le_mul_of_nonneg_right (by linarith [hk.2]) hW.1.le
      have h3 : (1 - τ [] W) * W ≤ g W (τ [] W) := by unfold g; nlinarith [hz0, hz]
      have hg0 : 0 < g W (τ [] W) := by unfold g; exact mul_pos hz0 (by linarith)
      nlinarith [hρl s, S.hρ0 s, hg0]
    have hlog : ∀ s, Real.log (ε * ρl) + Real.log W ≤ Real.log (ρ s * g W (τ [] W)) := fun s => by
      rw [← Real.log_mul (mul_pos hε0 hρl0).ne' hW.1.ne']
      exact Real.log_le_log (mul_pos (mul_pos hε0 hρl0) hW.1) (hlow s)
    have hs : ∀ s, β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W) ≤
        EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := fun s => by
      have hih := ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _
        (next_mem_undom S hW hk' hz s)
      have hmul := mul_le_mul_of_nonneg_left (hlog s) (pow_nonneg hβ0 n)
      nlinarith
    have hsum : β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W) ≤
        ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := by
      calc _ = ∑ s, p s * (β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W)) := by
            rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (S.hp0 s)
    have hmul := mul_le_mul_of_nonneg_left hsum hβ0
    simp only [EL]
    push_cast
    rw [pow_succ]
    nlinarith

/-- (iv) There exists an undominated stationary greedy policy attaining `VR` at EVERY initial wealth `W0 ∈ (0, R]`. -/
theorem greedy_value_R (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hS : SmallR β R (Lr p ρ) ε) :
    ∃ τ : List Sx → ℝ → ℝ, AdmUndom R τ ∧
      (∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc (lo ε W) (1 - ε)) ∧
      (∀ h₁ h₂ W, τ h₁ W = τ h₂ W) ∧
      ∀ W0 : XR R, Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 (VR S hβ0 hβ1 hS W0)) := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  obtain ⟨σ, hσ⟩ := greedy Hy
  obtain ⟨ρl, hρl0, hρl⟩ := exists_rho_lb S
  let τ : List Sx → ℝ → ℝ := fun _ W =>
    if h : W ∈ Ioc (0 : ℝ) R then κOf ε W (σ ⟨W, h⟩) else 1 - 1 / (2 * R)
  have hτI : ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc (lo ε W) (1 - ε) := fun h W hW => by
    simp only [τ, dite_eq_left hW]
    exact κOf_mem S.hR hS.bound hW (σ ⟨W, hW⟩)
  have hτU : ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc ε (1 - ε) ∧ (1 - τ h W) * W ≤ 1 :=
    fun h W hW => by
      simp only [τ, dite_eq_left hW]
      have hu := κOf_undom S.hR hS.pos hS.bound hW (σ ⟨W, hW⟩)
      exact ⟨hu.1, hu.2.2⟩
  have hτA : AdmUndom R τ := fun h W hW => by
    simp only [τ, dite_eq_left hW]
    have hu := κOf_undom S.hR hS.pos hS.bound hW (σ ⟨W, hW⟩)
    exact hu.2
  have hτσ : ∀ h (x : XR R), τ h x.1 = κOf ε x.1 (σ x) := fun h x => by
    simp only [τ, dite_eq_left x.2]
  refine ⟨τ, hτA, hτI, fun _ _ _ => rfl, fun W0 => ?_⟩
  have h1 : Tendsto (fun n => JU β (Lr p ρ) p ρ n τ W0.1) atTop (𝓝 (vstar Hy W0)) :=
    (greedy_tendsto Hy hσ W0).congr fun n =>
      (JU_eq_J_R S hβ0.le hβ1 hS.pos hS.bound n τ hτσ W0).symm
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => β ^ n * (n * Real.log (ε * ρl) + Real.log W0.1)) atTop (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (n : ℝ) * β ^ n) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1
      have b := (a.mul_const (Real.log (ε * ρl))).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log W0.1))
      simp only [zero_mul, add_zero] at b
      exact b.congr fun n => by ring
    have hRlim : Tendsto (fun n : ℕ => β ^ n * Real.log R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log R)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hRlim
      (fun n => EL_lower_R S hβ0.le hρl0 hρl hS.pos n τ hτU W0.1 W0.2)
      (fun n => (ET_le_EL_all S hβ0.le n τ hτA.toAll W0.1 W0.2).2)
  have hlim := h1.add ((tendsto_const_nhds (x := Real.log W0.1)).sub hEL |>.div_const (1 - β))
  simp only [sub_zero] at hlim
  unfold VR
  exact hlim.congr fun n => (JL_eq_all S hβ1 n τ hτA.toAll W0.1 W0.2).symm

/-! ### (v) Monotonicity of the value function `VR` in wealth -/

/-- (v) Strict monotonicity of `VR` in wealth via date-0 saving-matched coupling. -/
theorem V_strictMono (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    {W₁ W₂ : XR R} (hlt : W₁.1 < W₂.1) :
    VR S hβ0 hβ1 hS W₁ < VR S hβ0 hβ1 hS W₂ := by
  obtain ⟨τ₁, hτ₁, -, -, hconv₁⟩ := greedy_value_R S hβ0 hβ1 hS
  set κ₁ := τ₁ [] W₁.1
  set z₁ := (1 - κ₁) * W₁.1
  obtain ⟨hκ₁, hz₁⟩ := hτ₁ [] W₁.1 W₁.2
  have hz₁_pos : 0 < z₁ := mul_pos (by linarith [hκ₁.2]) W₁.2.1
  have hz₁_lt_W₁ : z₁ < W₁.1 := by nlinarith [hκ₁.1, W₁.2.1]
  let τ₂ : List Sx → ℝ → ℝ := fun h W =>
    match h with
    | [] => if W₁.1 ≤ W then 1 - z₁ / W else τ₁ [] W
    | _ :: _ => τ₁ h W
  have hτ₂ : AdmUndom R τ₂ := by
    intro h W hW
    cases h with
    | cons a rest => exact hτ₁ (a :: rest) W hW
    | nil =>
      simp only [τ₂]
      split_ifs with hle
      · have hdiv_pos : 0 < z₁ / W := div_pos hz₁_pos hW.1
        have hdiv_lt : z₁ / W < 1 := (div_lt_one hW.1).2 (hz₁_lt_W₁.trans_le hle)
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hz_eq : (1 - (1 - z₁ / W)) * W = z₁ := by
          field_simp [hW.1.ne']; ring
        rw [hz_eq]
        exact hz₁
      · exact hτ₁ [] W hW
  have hcont : ∀ s : Sx, (fun h => τ₂ (h ++ [s])) = (fun h => τ₁ (h ++ [s])) := fun s => by
    funext h W
    cases h <;> rfl
  have hτ₂_0 : τ₂ [] W₂.1 = 1 - z₁ / W₂.1 := by simp only [τ₂, hlt.le, ↓reduceIte]
  have hg_eq : g W₂.1 (τ₂ [] W₂.1) = g W₁.1 κ₁ := by
    rw [hτ₂_0]
    have hz_eq : (1 - (1 - z₁ / W₂.1)) * W₂.1 = z₁ := by
      field_simp [W₂.2.1.ne']; ring
    unfold g
    rw [hz_eq]
  have hc₂_eq : τ₂ [] W₂.1 * W₂.1 = W₂.1 - z₁ := by
    rw [hτ₂_0]; field_simp [W₂.2.1.ne']
  have hc₁_eq : κ₁ * W₁.1 = W₁.1 - z₁ := by ring
  set Δ := Real.log (W₂.1 - z₁) - Real.log (W₁.1 - z₁)
  have hΔ_pos : 0 < Δ := by
    have hlog := Real.log_lt_log (by linarith) (by linarith : W₁.1 - z₁ < W₂.1 - z₁)
    linarith
  have hJL_diff : ∀ n : ℕ, JL β p ρ (n + 1) τ₂ W₂.1 = JL β p ρ (n + 1) τ₁ W₁.1 + Δ := fun n => by
    simp only [JL, hc₂_eq, hcont, hg_eq]
    rw [show τ₁ [] W₁.1 * W₁.1 = W₁.1 - z₁ from hc₁_eq]
    dsimp only [Δ]
    ring
  have hconv₂_shift : Tendsto (fun n => JL β p ρ (n + 1) τ₂ W₂.1) atTop
      (𝓝 (VR S hβ0 hβ1 hS W₁ + Δ)) := by
    have h1 := ((hconv₁ W₁).comp (tendsto_add_atTop_nat 1)).add (tendsto_const_nhds (x := Δ))
    exact h1.congr fun n => (hJL_diff n).symm
  have hconv₂ : Tendsto (fun n => JL β p ρ n τ₂ W₂.1) atTop (𝓝 (VR S hβ0 hβ1 hS W₁ + Δ)) :=
    (tendsto_add_atTop_iff_nat 1).1 hconv₂_shift
  have hle_V := policy_optimal_undom S hβ0 hβ1 hS hτ₂ W₂ hconv₂
  linarith

/-- (v) Monotonicity of `VR` in wealth. -/
theorem V_mono (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    {W₁ W₂ : XR R} (hle : W₁.1 ≤ W₂.1) :
    VR S hβ0 hβ1 hS W₁ ≤ VR S hβ0 hβ1 hS W₂ := by
  rcases hle.eq_or_lt with heq | hlt
  · have : W₁ = W₂ := Subtype.ext heq
    rw [this]
  · exact (V_strictMono S hβ0 hβ1 hS hlt).le

/-! ### (vi) Full optimality on ALL well-posed rates (including dominated `1 < (1 − κ) W < 2`) -/

lemma bell_V_sub_eq (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    (x : XR R) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * x.1 < 2) :
    Real.log (κ * x.1) +
      β * ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ -
      VR S hβ0 hβ1 hS x =
    (r0 β x.1 κ + β / (1 - β) * Lr p ρ +
      β * ∑ s, p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)
        ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩) -
      vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) x := by
  have hg := g_mem_all x.2.1 hκ hz
  have h1 : (1 - β) ≠ 0 := by linarith
  have hsum : ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ =
      ∑ s, p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ +
        (Lr p ρ + Real.log (g x.1 κ)) / (1 - β) := by
    have e : ∀ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ =
        p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ +
          (p s * Real.log (ρ s) + p s * Real.log (g x.1 κ)) / (1 - β) := fun s => by
      unfold VR
      rw [Real.log_mul (S.hρ0 s).ne' hg.1.ne']
      ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.sum_mul, S.hp1, one_mul]
    rfl
  have hls := log_step_all (β := β) x.2.1 hκ hz hβ1
  rw [hsum, hls]
  unfold VR
  set Ssum := ∑ s, p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)
    ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩
  set vx := vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) x
  field_simp [h1]
  ring

/-- (vi) Every dominated well-posed rate strictly fails the Bellman equation. -/
theorem bell_V_dominated_lt (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hS : SmallR β R (Lr p ρ) ε) (x : XR R) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hz1 : 1 < (1 - κ) * x.1) (hz2 : (1 - κ) * x.1 < 2) :
    Real.log (κ * x.1) +
      β * ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz2 s⟩ <
      VR S hβ0 hβ1 hS x := by
  obtain ⟨_, hκ', hlt, _, _, hg_le⟩ := UndominatedRates.dominated hκ hz1
  set κ' := 1 - 1 / x.1
  have hz' : (1 - κ') * x.1 ≤ 1 := by
    have : (1 - κ') * x.1 = 1 := by dsimp only [κ']; field_simp [x.2.1.ne']; ring
    linarith
  have hz'2 : (1 - κ') * x.1 < 2 := by linarith
  have hlog_lt : Real.log (κ * x.1) < Real.log (κ' * x.1) :=
    Real.log_lt_log (mul_pos hκ.1 x.2.1) (mul_lt_mul_of_pos_right hlt x.2.1)
  have hV_le : ∀ s, VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz2 s⟩ ≤
      VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ', next_mem_all S x.2 hκ' hz'2 s⟩ := fun s =>
    V_mono S hβ0 hβ1 hS (mul_le_mul_of_nonneg_left hg_le (S.hρ0 s).le)
  have hsum_le : ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz2 s⟩ ≤
      ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ', next_mem_all S x.2 hκ' hz'2 s⟩ :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hV_le s) (S.hp0 s)
  have hbell' := bell_undom_all S hβ0 hβ1 hS x hκ' hz'
  have hsub' := bell_V_sub_eq S hβ0 hβ1 hS x hκ' hz'2
  have hV' : Real.log (κ' * x.1) +
      β * ∑ s, p s * VR S hβ0 hβ1 hS ⟨ρ s * g x.1 κ', next_mem_all S x.2 hκ' hz'2 s⟩ ≤
      VR S hβ0 hβ1 hS x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hβ0.le]

/-- (vi) The Bellman inequality holds on the ENTIRE well-posed domain `(1 − κ) W < 2`, for every `R ≥ 1`. -/
theorem bell_all_R (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    (x : XR R) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * x.1 < 2) :
    r0 β x.1 κ + β / (1 - β) * Lr p ρ +
      β * ∑ s, p s * vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)
        ⟨ρ s * g x.1 κ, next_mem_all S x.2 hκ hz s⟩ ≤
      vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) x := by
  by_cases h1 : (1 - κ) * x.1 ≤ 1
  · exact bell_undom_all S hβ0 hβ1 hS x hκ h1
  · push Not at h1
    have hlt := bell_V_dominated_lt S hβ0 hβ1 hS x hκ h1 hz
    have hsub := bell_V_sub_eq S hβ0 hβ1 hS x hκ hz
    linarith

theorem JU_le_all_R (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : SmallR β R (Lr p ρ) ε)
    (n : ℕ) :
    ∀ τ, AdmAll R τ → ∀ W (hW : W ∈ Ioc (0 : ℝ) R),
      JU β (Lr p ρ) p ρ n τ W ≤ vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound) ⟨W, hW⟩ +
        β ^ n * ‖vstar (HS_R S hβ0.le hβ1 hS.pos hS.bound)‖ := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  induction n with
  | zero =>
    intro τ _ W hW
    have hnorm := (vstar Hy).norm_coe_le_norm ⟨W, hW⟩
    rw [Real.norm_eq_abs] at hnorm
    simp only [JU, pow_zero, one_mul]; linarith [neg_abs_le (vstar Hy ⟨W, hW⟩)]
  | succ n ih =>
    intro τ hτ W hW
    obtain ⟨hk, hz⟩ := hτ [] W hW
    have hE : ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) ≤
        ∑ s, p s * vstar Hy ⟨ρ s * g W (τ [] W), next_mem_all S hW hk hz s⟩ +
          β ^ n * ‖vstar Hy‖ := by
      calc _ ≤ ∑ s, p s * (vstar Hy ⟨ρ s * g W (τ [] W), next_mem_all S hW hk hz s⟩ +
              β ^ n * ‖vstar Hy‖) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ih _ (fun h W' hW' => hτ _ W' hW') _ _) (S.hp0 s)
        _ = _ := by rw [Finset.sum_congr rfl fun s _ => mul_add (p s) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, S.hp1, one_mul]
    have h1 := bell_all_R S hβ0 hβ1 hS ⟨W, hW⟩ hk hz
    have h2 := mul_le_mul_of_nonneg_left hE hβ0.le
    simp only [JU]
    rw [pow_succ]
    nlinarith

/-- (vi) No well-posed history-dependent policy (even one playing dominated rates) beats `VR`. -/
theorem policy_optimal_all_R (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hS : SmallR β R (Lr p ρ) ε) {τ : List Sx → ℝ → ℝ} (hτ : AdmAll R τ) (W0 : XR R) {U : ℝ}
    (hU : Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 U)) : U ≤ VR S hβ0 hβ1 hS W0 := by
  set Hy := HS_R S hβ0.le hβ1 hS.pos hS.bound
  have hET : Tendsto (fun n => ET β p ρ n τ W0.1) atTop (𝓝 0) := by
    have hdiff := (hU.comp (tendsto_add_atTop_nat 1)).sub hU
    simp only [sub_self] at hdiff
    refine hdiff.congr fun n => ?_
    simp only [Function.comp, JL_succ n τ W0.1]; ring
  have hRlim : Tendsto (fun n : ℕ => β ^ n * Real.log R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log R)
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hET hRlim
      (fun n => (ET_le_EL_all S hβ0.le n τ hτ W0.1 W0.2).1)
      (fun n => (ET_le_EL_all S hβ0.le n τ hτ W0.1 W0.2).2)
  have hb : ∀ n, JL β p ρ n τ W0.1 ≤
      vstar Hy W0 + β ^ n * ‖vstar Hy‖ + (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β) := fun n => by
    rw [JL_eq_all S hβ1 n τ hτ W0.1 W0.2]
    have := JU_le_all_R S hβ0 hβ1 hS n τ hτ W0.1 W0.2
    linarith
  have hlim : Tendsto (fun n => vstar Hy W0 + β ^ n * ‖vstar Hy‖ +
      (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β)) atTop
      (𝓝 (vstar Hy W0 + 0 * ‖vstar Hy‖ + (Real.log W0.1 - 0) / (1 - β))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const _)).add
      ((tendsto_const_nhds.sub hEL).div_const _)
  simp only [zero_mul, add_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hU hlim hb

/-- Package theorem: for EVERY finite upper bound `R ≥ 1` (including every `R ≥ 2`), there exist a
strictly increasing value function `V` on `(0, R]` and an undominated stationary optimal policy `τ*`
that beats every well-posed history-dependent policy on `(0, R]`. -/
theorem optimal_stationary_policy_unbounded_R (S : ShockR R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (V : XR R → ℝ) (τstar : List Sx → ℝ → ℝ),
      (∀ W₁ W₂ : XR R, W₁.1 < W₂.1 → V W₁ < V W₂) ∧
      AdmUndom R τstar ∧
      (∀ h₁ h₂ W, τstar h₁ W = τstar h₂ W) ∧
      (∀ W0 : XR R, Tendsto (fun n => JL β p ρ n τstar W0.1) atTop (𝓝 (V W0))) ∧
      (∀ (τ : List Sx → ℝ → ℝ), AdmAll R τ → ∀ (W0 : XR R) {U : ℝ},
        Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 U) → U ≤ V W0) := by
  obtain ⟨ε, hS⟩ := eps_exists_R S.hR hβ0 hβ1 (Lr p ρ)
  obtain ⟨τstar, hτA, -, hstat, hconv⟩ := greedy_value_R S hβ0 hβ1 hS
  exact ⟨VR S hβ0 hβ1 hS, τstar,
    fun _ _ hlt => V_strictMono S hβ0 hβ1 hS hlt,
    hτA, hstat, hconv,
    fun _ hτ W0 _ hU => policy_optimal_all_R S hβ0 hβ1 hS hτ W0 hU⟩

end LogShockUnboundedR

end

#print axioms LogShockUnboundedR.HS_R
#print axioms LogShockUnboundedR.bell_undom_all
#print axioms LogShockUnboundedR.V_strictMono
#print axioms LogShockUnboundedR.bell_V_dominated_lt
#print axioms LogShockUnboundedR.bell_all_R
#print axioms LogShockUnboundedR.policy_optimal_all_R
#print axioms LogShockUnboundedR.greedy_value_R
#print axioms LogShockUnboundedR.optimal_stationary_policy_unbounded_R
