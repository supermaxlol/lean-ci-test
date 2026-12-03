import ShockRange
import StochasticInfinite

/-! Stage 766 (draft): the 746 theorem on the wealth range `(0, R]`, `1 ≤ R < 2` (762's open item).

Stage 746 proved that log rewards with finitely many multiplicative shocks `ρ(s) ∈ (0, 1]` in 708's price-impact
model have an optimal stationary policy. Stage 762 showed that for shocks up to `R < 2` the range `(0, R]` is
invariant. Here the whole 746 argument is re-instantiated on `(0, R]` with shocks `0 < ρ(s) ≤ R`:
(i)   `HS`: the transformed, truncated problem satisfies 739's hypotheses on `(0, R]`; the factor
      `log(2 − (1 − κ)W)` now lies in `[log(2 − R), log 2]` (it was `[0, log 2]`).
(ii)  `ustar_le`, `ustar_ge`: `ε`-free bounds on `u*`; the lower one gains `β/(1 − β)·log(2 − R)`.
(iii) `bell_all`: for small `ε` the Bellman inequality holds for every `κ ∈ (0, 1)`.
(iv)  `JU_le`, `JL_eq`, `JL_succ`, `ET_le_EL`: as in 746, except `E βⁿ log Wₙ ≤ βⁿ log R` (was `≤ 0`).
(v)   `policy_optimal`, `greedy_value`: no admissible history-dependent policy beats
      `V(W₀) = u*(W₀) + log W₀/(1 − β)`, and the greedy stationary policy attains it.
At `R = 1` this is 746. With 762 (`R ≥ 2` is ill-posed) the shock range is settled for finitely many shocks.
Not claimed: continuous shock distributions.
Status: draft. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace LogShockR
open LogInfinite (g r0 clamp clamp_mem clamp_id Icc_sub clamp_cont)
open StochasticInfinite (Hyp vstar bell le_bell greedy J Ev obj greedy_tendsto)

/-- States: wealth in `(0, R]`. -/
abbrev X (R : ℝ) := {W : ℝ // W ∈ Ioc (0 : ℝ) R}

variable {R : ℝ}

lemma z_mem {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - κ) * W ∧ (1 - κ) * W ≤ R := by
  have h1 : 0 < κ * W := mul_pos hκ.1 hW.1
  have e : (1 - κ) * W = W - κ * W := by ring
  exact ⟨mul_pos (by linarith [hκ.2]) hW.1, by linarith [hW.2]⟩

lemma two_sub (hR2 : R < 2) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    2 - R ≤ 2 - (1 - κ) * W ∧ 2 - (1 - κ) * W ≤ 2 ∧ 0 < 2 - (1 - κ) * W := by
  obtain ⟨h0, h1⟩ := z_mem hW hκ; refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma g_pos (hR2 : R < 2) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) : 0 < g W κ := by
  unfold g; exact mul_pos (z_mem hW hκ).1 (two_sub hR2 hW hκ).2.2

/-- Shock primitives with bound `R`. -/
structure Shock {Sx : Type*} [Fintype Sx] (R : ℝ) (p ρ : Sx → ℝ) : Prop where
  hR1 : 1 ≤ R
  hR2 : R < 2
  hp0 : ∀ s, 0 ≤ p s
  hp1 : ∑ s, p s = 1
  hρ0 : ∀ s, 0 < ρ s
  hρR : ∀ s, ρ s ≤ R

variable {Sx : Type*} [Fintype Sx]

def Lr (p ρ : Sx → ℝ) : ℝ := ∑ s, p s * Real.log (ρ s)

variable {p ρ : Sx → ℝ}

lemma Lr_le (S : Shock R p ρ) : Lr p ρ ≤ Real.log R := by
  unfold Lr
  calc ∑ s, p s * Real.log (ρ s) ≤ ∑ s, p s * Real.log R :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (Real.log_le_log (S.hρ0 s) (S.hρR s)) (S.hp0 s)
    _ = Real.log R := by rw [← Finset.sum_mul, S.hp1, one_mul]

lemma next_mem (S : Shock R p ρ) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) (s : Sx) :
    ρ s * g W κ ∈ Ioc (0 : ℝ) R := by
  have h0 := g_pos S.hR2 hW hκ
  have h1 := ShockRange.g_le_one W κ
  exact ⟨mul_pos (S.hρ0 s) h0, by nlinarith [S.hρ0 s, S.hρR s]⟩

variable {β ε : ℝ}

/-- The factor bound `ℓ = log (2 − R) ≤ 0`. -/
def ell (R : ℝ) : ℝ := Real.log (2 - R)

lemma ell_nonpos (S : Shock R p ρ) : ell R ≤ 0 := Real.log_nonpos (by linarith [S.hR2]) (by linarith [S.hR1])

lemma log_two_sub (S : Shock R p ρ) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ell R ≤ Real.log (2 - (1 - κ) * W) ∧ Real.log (2 - (1 - κ) * W) ≤ Real.log 2 := by
  have h := two_sub S.hR2 hW hκ
  exact ⟨Real.log_le_log (by linarith [S.hR2]) h.1, Real.log_le_log h.2.2 h.2.1⟩

/-- Transformed reward and shocked transition with the clamped action. -/
def rs (β ε L : ℝ) (x : X R) (κ : ℝ) : ℝ := r0 β x.1 (clamp ε κ) + β / (1 - β) * L

def fs (S : Shock R p ρ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X R) (κ : ℝ) (s : Sx) : X R :=
  ⟨ρ s * g x.1 (clamp ε κ), next_mem S x.2 (Icc_sub hε0 (clamp_mem hε κ)) s⟩

lemma r0_le (S : Shock R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) : r0 β W κ ≤ β / (1 - β) * Real.log 2 := by
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
  have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
  have a3 := (log_two_sub S hW hκ).2
  unfold r0
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc]

/-- The reward bound. -/
def Rb (β ε R L : ℝ) : ℝ :=
  -Real.log ε + β / (1 - β) * (-Real.log ε - ell R + Real.log 2) + β / (1 - β) * |L|

lemma rs_abs (S : Shock R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (L : ℝ)
    (x : X R) (κ : ℝ) : |rs β ε L x κ| ≤ Rb β ε R L := by
  have hk := clamp_mem hε κ
  have hk' := Icc_sub hε0 hk
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have b1 : Real.log ε ≤ Real.log (clamp ε κ) := Real.log_le_log hε0 hk.1
  have b2 : Real.log ε ≤ Real.log (1 - clamp ε κ) := Real.log_le_log hε0 (by linarith [hk.2])
  have b3 := (log_two_sub S x.2 hk').1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (by linarith)
  have hℓ := ell_nonpos S
  have up := r0_le S hβ0 hβ1 x.2 hk'
  have lo : Real.log ε + β / (1 - β) * (Real.log ε + ell R) ≤ r0 β x.1 (clamp ε κ) := by
    unfold r0
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add b2 b3) hc]
  have hL : |β / (1 - β) * L| = β / (1 - β) * |L| := by rw [abs_mul, abs_of_nonneg hc]
  have h1 : |r0 β x.1 (clamp ε κ)| ≤ -Real.log ε + β / (1 - β) * (-Real.log ε - ell R + Real.log 2) := by
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg hc hl2, mul_nonneg hc (neg_nonneg.2 hle)]
    · nlinarith [mul_nonneg hc hl2, mul_nonneg hc (neg_nonneg.2 hle), mul_nonneg hc (neg_nonneg.2 hℓ)]
  unfold rs Rb
  calc _ ≤ |r0 β x.1 (clamp ε κ)| + |β / (1 - β) * L| := abs_add_le _ _
    _ ≤ _ := by rw [hL]; linarith

/-- (i) 739's hypotheses on `(0, R]`. -/
theorem HS (S : Shock R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    Hyp (Icc ε (1 - ε)) (rs β ε (Lr p ρ)) (fs S hε0 hε) p β (Rb β ε R (Lr p ρ)) := by
  have hK : Continuous fun q : X R × ℝ => clamp ε q.2 := (clamp_cont ε).comp continuous_snd
  have hW : Continuous fun q : X R × ℝ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨isCompact_Icc, ⟨ε, ⟨le_rfl, by linarith⟩⟩, ?_, fun s => ?_, fun x a => rs_abs S hβ0 hβ1 hε0 hε _ x a,
    S.hp0, S.hp1, hβ0, hβ1⟩
  · show Continuous fun q : X R × ℝ => r0 β q.1.1 (clamp ε q.2) + β / (1 - β) * Lr p ρ
    unfold r0
    have hk := fun q : X R × ℝ => Icc_sub hε0 (clamp_mem hε q.2)
    have n1 : ∀ q : X R × ℝ, clamp ε q.2 ≠ 0 := fun q => (hk q).1.ne'
    have n2 : ∀ q : X R × ℝ, 1 - clamp ε q.2 ≠ 0 := fun q => by linarith [(hk q).2]
    have n3 : ∀ q : X R × ℝ, 2 - (1 - clamp ε q.2) * q.1.1 ≠ 0 :=
      fun q => (two_sub S.hR2 q.1.2 (hk q)).2.2.ne'
    exact ((hK.log n1).add (continuous_const.mul
      (((continuous_const.sub hK).log n2).add
        ((continuous_const.sub ((continuous_const.sub hK).mul hW)).log n3)))).add continuous_const
  · show Continuous fun q : X R × ℝ => fs S hε0 hε q.1 q.2 s
    unfold fs g
    exact Continuous.subtype_mk (continuous_const.mul (((continuous_const.sub hK).mul hW).mul
      (continuous_const.sub ((continuous_const.sub hK).mul hW)))) _

/-- The point `W = 1`. -/
def one (S : Shock R p ρ) : X R := ⟨1, by norm_num, S.hR1⟩

section bounds
variable (S : Shock R p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)

lemma vbdd : BddAbove (range fun x => vstar (HS S hβ0 hβ1 hε0 hε) x) ∧
    BddBelow (range fun x => vstar (HS S hβ0 hβ1 hε0 hε) x) := by
  set v := vstar (HS S hβ0 hβ1 hε0 hε)
  have hb : ∀ x, |v x| ≤ ‖v‖ := fun x => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x
  exact ⟨⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hb x)⟩,
    ⟨-‖v‖, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (v x), hb x]⟩⟩

/-- Upper constant. -/
def Uc (β R L : ℝ) : ℝ := (β / (1 - β) * Real.log 2 + β / (1 - β) * L) / (1 - β)

/-- (ii) Upper bound on `u*`, independent of `ε`. -/
theorem ustar_le (x : X R) : vstar (HS S hβ0 hβ1 hε0 hε) x ≤ Uc β R (Lr p ρ) := by
  set Hy := HS S hβ0 hβ1 hε0 hε
  set sp := ⨆ y, vstar Hy y
  have hB := (vbdd S hβ0 hβ1 hε0 hε).1
  have step : ∀ y, vstar Hy y ≤ β / (1 - β) * Real.log 2 + β / (1 - β) * Lr p ρ + β * sp := fun y => by
    rw [bell Hy y]
    apply csSup_le (Hy.hne.image _)
    rintro _ ⟨a, -, rfl⟩
    have hE : Ev (fs S hε0 hε) p (vstar Hy) y a ≤ sp := by
      unfold Ev
      calc ∑ s, p s * vstar Hy (fs S hε0 hε y a s) ≤ ∑ s, p s * sp :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_ciSup hB _) (S.hp0 s)
        _ = sp := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have := mul_le_mul_of_nonneg_left hE hβ0
    have hr := r0_le S hβ0 hβ1 y.2 (Icc_sub hε0 (clamp_mem hε a))
    simp only [obj, rs]
    linarith
  have : Nonempty (X R) := ⟨one S⟩
  have hs : sp ≤ β / (1 - β) * Real.log 2 + β / (1 - β) * Lr p ρ + β * sp := ciSup_le step
  have h1 : 0 < 1 - β := by linarith
  have hs' : sp ≤ Uc β R (Lr p ρ) := by unfold Uc; rw [le_div_iff₀ h1]; linarith
  exact (le_ciSup hB x).trans hs'

/-- The lower constant: transformed reward of `κ = 1/2`, worst factor. -/
def Rh (β R : ℝ) : ℝ := Real.log (1 / 2) + β / (1 - β) * (Real.log (1 / 2) + ell R)

/-- (ii) Lower bound on `u*`, independent of `ε`. -/
theorem ustar_ge (x : X R) :
    (Rh β R + β / (1 - β) * Lr p ρ) / (1 - β) ≤ vstar (HS S hβ0 hβ1 hε0 hε) x := by
  set Hy := HS S hβ0 hβ1 hε0 hε
  set i := ⨅ y, vstar Hy y
  have hB := (vbdd S hβ0 hβ1 hε0 hε).2
  have hhalf : (1 / 2 : ℝ) ∈ Icc ε (1 - ε) := ⟨hε, by linarith⟩
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have step : ∀ y, Rh β R + β / (1 - β) * Lr p ρ + β * i ≤ vstar Hy y := fun y => by
    have h1 := le_bell Hy y hhalf
    have hE : i ≤ Ev (fs S hε0 hε) p (vstar Hy) y (1 / 2) := by
      unfold Ev
      calc i = ∑ s, p s * i := by rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ciInf_le hB _) (S.hp0 s)
    have h2 := mul_le_mul_of_nonneg_left hE hβ0
    have h3 : Rh β R + β / (1 - β) * Lr p ρ ≤ rs β ε (Lr p ρ) y (1 / 2) := by
      unfold rs r0 Rh
      rw [clamp_id hhalf]
      have hk : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have := (log_two_sub S y.2 hk).1
      have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    simp only [obj] at h1
    linarith
  have : Nonempty (X R) := ⟨one S⟩
  have hi : Rh β R + β / (1 - β) * Lr p ρ + β * i ≤ i := le_ciInf step
  have h1 : 0 < 1 - β := by linarith
  have hi' : (Rh β R + β / (1 - β) * Lr p ρ) / (1 - β) ≤ i := by rw [div_le_iff₀ h1]; linarith
  exact hi'.trans (ciInf_le hB x)

end bounds

/-- The constant `ε` must beat. -/
def Kc (β R L : ℝ) : ℝ :=
  (Rh β R + β / (1 - β) * L) / (1 - β) - β * Uc β R L - β / (1 - β) * Real.log 2 - β / (1 - β) * L

structure Small (β R L ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1 / 2
  lo : Real.log ε < Kc β R L
  hi : β / (1 - β) * Real.log ε < Kc β R L

theorem eps_exists (hβ0 : 0 < β) (hβ1 : β < 1) (R L : ℝ) : ∃ ε, Small β R L ε := by
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  set K := min (Kc β R L) (Kc β R L / (β / (1 - β))) - 1 with hK
  refine ⟨min (1 / 2) (Real.exp K), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_, ?_⟩ <;>
  · have hl : Real.log (min (1 / 2) (Real.exp K)) ≤ K := by
      calc Real.log (min (1 / 2) (Real.exp K)) ≤ Real.log (Real.exp K) :=
            Real.log_le_log (lt_min (by norm_num) (Real.exp_pos _)) (min_le_right _ _)
        _ = K := Real.log_exp K
    first
    | (have := min_le_left (Kc β R L) (Kc β R L / (β / (1 - β))); linarith [hK])
    | (have h2 := min_le_right (Kc β R L) (Kc β R L / (β / (1 - β)))
       have h3 : Real.log (min (1 / 2) (Real.exp K)) < Kc β R L / (β / (1 - β)) := by linarith [hK]
       have := mul_lt_mul_of_pos_left h3 hc
       rwa [mul_div_cancel₀ _ hc.ne'] at this)

/-- (iii) The truncation does not bind. -/
theorem bell_all (S : Shock R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β R (Lr p ρ) ε) (x : X R)
    {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    r0 β x.1 κ + β / (1 - β) * Lr p ρ +
      β * ∑ s, p s * vstar (HS S hβ0.le hβ1 hS.pos hS.half) ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ ≤
      vstar (HS S hβ0.le hβ1 hS.pos hS.half) x := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  by_cases hA : κ ∈ Icc ε (1 - ε)
  · have := le_bell Hy x hA
    have e1 : rs β ε (Lr p ρ) x κ = r0 β x.1 κ + β / (1 - β) * Lr p ρ := by unfold rs; rw [clamp_id hA]
    have e2 : Ev (fs S hS.pos hS.half) p (vstar Hy) x κ =
        ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ := by
      unfold Ev fs
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 3; rw [clamp_id hA]
    rw [e1, e2] at this; exact this
  · have hE : ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ ≤ Uc β R (Lr p ρ) := by
      calc _ ≤ ∑ s, p s * Uc β R (Lr p ρ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ustar_le S hβ0.le hβ1 hS.pos hS.half _) (S.hp0 s)
        _ = _ := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have hU := mul_le_mul_of_nonneg_left hE hβ0.le
    have hL := ustar_ge S hβ0.le hβ1 hS.pos hS.half x
    have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
    have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
    have a3 := (log_two_sub S x.2 hκ).2
    have hr : r0 β x.1 κ < Kc β R (Lr p ρ) + β / (1 - β) * Real.log 2 := by
      unfold r0
      simp only [Set.mem_Icc, not_and_or, not_le] at hA
      rcases hA with h | h
      · have : Real.log κ < Real.log ε := Real.log_lt_log hκ.1 h
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc.le, hS.lo]
      · have : Real.log (1 - κ) < Real.log ε := Real.log_lt_log (by linarith [hκ.2]) (by linarith)
        nlinarith [mul_lt_mul_of_pos_left this hc, mul_le_mul_of_nonneg_left a3 hc.le, hS.hi]
    unfold Kc at hr
    linarith

/-- One-period telescoping identity on `(0, R]`. -/
lemma log_step (hR2 : R < 2) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hβ1 : β < 1) :
    Real.log (κ * W) = r0 β W κ + Real.log W / (1 - β) - β * Real.log (g W κ) / (1 - β) := by
  have n1 : κ ≠ 0 := hκ.1.ne'
  have n2 : 1 - κ ≠ 0 := by linarith [hκ.2]
  have n3 : 2 - (1 - κ) * W ≠ 0 := (two_sub hR2 hW hκ).2.2.ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have eg : Real.log (g W κ) = Real.log (1 - κ) + Real.log W + Real.log (2 - (1 - κ) * W) := by
    unfold g; rw [Real.log_mul (mul_ne_zero n2 hW.1.ne') n3, Real.log_mul n2 hW.1.ne']
  rw [Real.log_mul n1 hW.1.ne', eg]
  unfold r0
  field_simp
  ring

/-! ### History-dependent policies on wealth -/

def JU (β L : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, τ, W => r0 β W (τ [] W) + β / (1 - β) * L +
      β * ∑ s, p s * JU β L p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

def JL (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, τ, W => Real.log (τ [] W * W) +
      β * ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

def EL (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, W => Real.log W
  | n + 1, τ, W => β * ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

def ET (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, τ, W => Real.log (τ [] W * W)
  | n + 1, τ, W => β * ∑ s, p s * ET β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

def Adm (R : ℝ) (τ : List Sx → ℝ → ℝ) : Prop := ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Ioo (0 : ℝ) 1

/-- (iv) Transformed value of any admissible policy. -/
theorem JU_le (S : Shock R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β R (Lr p ρ) ε) (n : ℕ) :
    ∀ τ, Adm R τ → ∀ W (hW : W ∈ Ioc (0 : ℝ) R),
      JU β (Lr p ρ) p ρ n τ W ≤ vstar (HS S hβ0.le hβ1 hS.pos hS.half) ⟨W, hW⟩ +
        β ^ n * ‖vstar (HS S hβ0.le hβ1 hS.pos hS.half)‖ := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  induction n with
  | zero =>
    intro τ _ W hW
    have := (vstar Hy).norm_coe_le_norm ⟨W, hW⟩
    rw [Real.norm_eq_abs] at this
    simp only [JU, pow_zero, one_mul]; linarith [neg_abs_le (vstar Hy ⟨W, hW⟩)]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hE : ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) ≤
        ∑ s, p s * vstar Hy ⟨ρ s * g W (τ [] W), next_mem S hW hk s⟩ + β ^ n * ‖vstar Hy‖ := by
      calc _ ≤ ∑ s, p s * (vstar Hy ⟨ρ s * g W (τ [] W), next_mem S hW hk s⟩ + β ^ n * ‖vstar Hy‖) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ih _ (fun h W' hW' => hτ _ W' hW') _ _) (S.hp0 s)
        _ = _ := by rw [Finset.sum_congr rfl fun s _ => mul_add (p s) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, S.hp1, one_mul]
    have h1 := bell_all S hβ0 hβ1 hS ⟨W, hW⟩ hk
    have h2 := mul_le_mul_of_nonneg_left hE hβ0.le
    simp only [JU]
    rw [pow_succ]
    nlinarith

/-- (iv) Log utility = transformed value + boundary terms. -/
theorem JL_eq (S : Shock R p ρ) (hβ1 : β < 1) (n : ℕ) :
    ∀ τ, Adm R τ → ∀ W, W ∈ Ioc (0 : ℝ) R →
      JL β p ρ n τ W = JU β (Lr p ρ) p ρ n τ W + (Real.log W - EL β p ρ n τ W) / (1 - β) := by
  induction n with
  | zero => intro τ _ W _; simp [JL, JU, EL]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hg := g_pos S.hR2 hW hk
    set G := g W (τ [] W)
    have e : ∀ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (p s * Real.log (ρ s) + p s * Real.log G - p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) /
          (1 - β) := fun s => by
      rw [ih _ (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk s),
        Real.log_mul (S.hρ0 s).ne' hg.ne']
      ring
    have hsum : ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (Lr p ρ + Real.log G - ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) / (1 - β) := by
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, S.hp1, one_mul]
      rfl
    have hls := log_step (β := β) S.hR2 hW hk hβ1
    have h1 : (1 - β) ≠ 0 := by linarith
    simp only [JL, JU, EL]
    rw [hsum, hls]
    field_simp
    ring

/-- (iv) Successive differences of the log value. -/
theorem JL_succ (n : ℕ) : ∀ τ W, JL β p ρ (n + 1) τ W = JL β p ρ n τ W + ET β p ρ n τ W := by
  induction n with
  | zero => intro τ W; simp [JL, ET]
  | succ n ih =>
    intro τ W
    show Real.log (τ [] W * W) + β * ∑ s, p s * JL β p ρ (n + 1) (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) =
      (Real.log (τ [] W * W) + β * ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))) +
        β * ∑ s, p s * ET β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))
    simp only [ih, mul_add, Finset.sum_add_distrib]
    ring

/-- (iv) `ET ≤ EL ≤ βⁿ log R`. -/
theorem ET_le_EL (S : Shock R p ρ) (hβ0 : 0 ≤ β) (n : ℕ) :
    ∀ τ, Adm R τ → ∀ W, W ∈ Ioc (0 : ℝ) R →
      ET β p ρ n τ W ≤ EL β p ρ n τ W ∧ EL β p ρ n τ W ≤ β ^ n * Real.log R := by
  induction n with
  | zero =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    refine ⟨Real.log_le_log (mul_pos hk.1 hW.1) (by nlinarith [hk.2, hW.1]), ?_⟩
    simp only [EL, pow_zero, one_mul]
    exact Real.log_le_log hW.1 hW.2
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hs := fun s => ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk s)
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hs s).1 (S.hp0 s)) hβ0, ?_⟩
    have hsum : ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) ≤ β ^ n * Real.log R :=
      calc _ ≤ ∑ s, p s * (β ^ n * Real.log R) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s).2 (S.hp0 s)
        _ = _ := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have := mul_le_mul_of_nonneg_left hsum hβ0
    simp only [EL]
    rw [pow_succ]
    linarith

lemma pow_log_tendsto (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) :
    Tendsto (fun n : ℕ => β ^ n * c) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const c
  simpa using this

/-- The value function of the original problem. -/
def V (S : Shock R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β R (Lr p ρ) ε) (W0 : X R) : ℝ :=
  vstar (HS S hβ0.le hβ1 hS.pos hS.half) W0 + Real.log W0.1 / (1 - β)

/-- (v) No admissible history-dependent policy whose expected log utility converges beats `V`. -/
theorem policy_optimal (S : Shock R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β R (Lr p ρ) ε)
    {τ : List Sx → ℝ → ℝ} (hτ : Adm R τ) (W0 : X R) {U : ℝ}
    (hU : Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 U)) : U ≤ V S hβ0 hβ1 hS W0 := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  have hET : Tendsto (fun n => ET β p ρ n τ W0.1) atTop (𝓝 0) := by
    have := (hU.comp (tendsto_add_atTop_nat 1)).sub hU
    simp only [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, JL_succ n τ W0.1]; ring
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hET (pow_log_tendsto hβ0.le hβ1 (Real.log R))
      (fun n => (ET_le_EL S hβ0.le n τ hτ W0.1 W0.2).1) (fun n => (ET_le_EL S hβ0.le n τ hτ W0.1 W0.2).2)
  have hb : ∀ n, JL β p ρ n τ W0.1 ≤
      vstar Hy W0 + β ^ n * ‖vstar Hy‖ + (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β) := fun n => by
    rw [JL_eq S hβ1 n τ hτ W0.1 W0.2]
    have := JU_le S hβ0 hβ1 hS n τ hτ W0.1 W0.2
    linarith
  have hlim : Tendsto (fun n => vstar Hy W0 + β ^ n * ‖vstar Hy‖ +
      (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β)) atTop
      (𝓝 (vstar Hy W0 + 0 * ‖vstar Hy‖ + (Real.log W0.1 - 0) / (1 - β))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const _)).add
      ((tendsto_const_nhds.sub hEL).div_const _)
  simp only [zero_mul, add_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hU hlim hb

/-- Transformed value of a policy that follows a stationary rule `σ` agrees with 739's `J`. -/
lemma JU_eq_J (S : Shock R p ρ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    {σ : X R → ℝ} (hσ : ∀ x, σ x ∈ Icc ε (1 - ε)) (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ, (∀ h (x : X R), τ h x.1 = σ x) → ∀ x : X R,
      JU β (Lr p ρ) p ρ n τ x.1 = J (rs β ε (Lr p ρ)) (fs S hε0 hε) p β n (fun _ => σ) x := by
  induction n with
  | zero => intro τ _ x; rfl
  | succ n ih =>
    intro τ hτ x
    have e0 : τ [] x.1 = σ x := hτ [] x
    have e1 : rs β ε (Lr p ρ) x (σ x) = r0 β x.1 (σ x) + β / (1 - β) * Lr p ρ := by
      unfold rs; rw [clamp_id (hσ x)]
    have e2 : ∀ s, (fs S hε0 hε x (σ x) s).1 = ρ s * g x.1 (σ x) := fun s => by
      unfold fs; simp only; rw [clamp_id (hσ x)]
    show r0 β x.1 (τ [] x.1) + β / (1 - β) * Lr p ρ +
        β * ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g x.1 (τ [] x.1)) =
      rs β ε (Lr p ρ) x (σ x) + β * ∑ s, p s * J (rs β ε (Lr p ρ)) (fs S hε0 hε) p β n (fun _ => σ)
        (fs S hε0 hε x (σ x) s)
    rw [e0, e1]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (fun h => τ (h ++ [s])) (fun h y => hτ _ y), e2]

/-- Along a policy with actions in `[ε, 1 − ε]`, expected `βⁿ log Wₙ` is bounded below. -/
lemma EL_lower (S : Shock R p ρ) (hβ0 : 0 ≤ β) {ρl : ℝ} (hρl0 : 0 < ρl) (hρl : ∀ s, ρl ≤ ρ s)
    (hε0 : 0 < ε) (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ, (∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc ε (1 - ε)) →
      ∀ W, W ∈ Ioc (0 : ℝ) R →
        β ^ n * (n * Real.log (ε * (2 - R) * ρl) + Real.log W) ≤ EL β p ρ n τ W := by
  have hc : 0 < 2 - R := by linarith [S.hR2]
  induction n with
  | zero => intro τ _ W _; simp [EL]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hk' := Icc_sub hε0 hk
    have hz := z_mem hW hk'
    have h2s := two_sub S.hR2 hW hk'
    have hlow : ∀ s, ε * (2 - R) * ρl * W ≤ ρ s * g W (τ [] W) := fun s => by
      have h2 : ε * W ≤ (1 - τ [] W) * W := mul_le_mul_of_nonneg_right (by linarith [hk.2]) hW.1.le
      have h3 : (1 - τ [] W) * W * (2 - R) ≤ g W (τ [] W) := by
        unfold g; exact mul_le_mul_of_nonneg_left h2s.1 hz.1.le
      have h4 : ε * W * (2 - R) ≤ g W (τ [] W) := le_trans (mul_le_mul_of_nonneg_right h2 hc.le) h3
      have hg := g_pos S.hR2 hW hk'
      have h5 : ρl * g W (τ [] W) ≤ ρ s * g W (τ [] W) := mul_le_mul_of_nonneg_right (hρl s) hg.le
      nlinarith
    have hpos : 0 < ε * (2 - R) * ρl := mul_pos (mul_pos hε0 hc) hρl0
    have hlog : ∀ s, Real.log (ε * (2 - R) * ρl) + Real.log W ≤ Real.log (ρ s * g W (τ [] W)) := fun s => by
      rw [← Real.log_mul hpos.ne' hW.1.ne']
      exact Real.log_le_log (mul_pos hpos hW.1) (hlow s)
    have hs : ∀ s, β ^ n * ((n + 1) * Real.log (ε * (2 - R) * ρl) + Real.log W) ≤
        EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := fun s => by
      have := ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk' s)
      have := mul_le_mul_of_nonneg_left (hlog s) (pow_nonneg hβ0 n)
      nlinarith
    have hsum : β ^ n * ((n + 1) * Real.log (ε * (2 - R) * ρl) + Real.log W) ≤
        ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := by
      calc _ = ∑ s, p s * (β ^ n * ((n + 1) * Real.log (ε * (2 - R) * ρl) + Real.log W)) := by
            rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (S.hp0 s)
    have := mul_le_mul_of_nonneg_left hsum hβ0
    simp only [EL]
    push_cast
    rw [pow_succ]
    nlinarith

/-- (v) The greedy stationary policy attains `V`. -/
theorem greedy_value (S : Shock R p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β R (Lr p ρ) ε)
    {ρl : ℝ} (hρl0 : 0 < ρl) (hρl : ∀ s, ρl ≤ ρ s) (W0 : X R) :
    ∃ τ : List Sx → ℝ → ℝ, Adm R τ ∧ (∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc ε (1 - ε)) ∧
      Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 (V S hβ0 hβ1 hS W0)) := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  obtain ⟨σ, hσ⟩ := greedy Hy
  let τ : List Sx → ℝ → ℝ := fun _ W => if h : W ∈ Ioc (0 : ℝ) R then σ ⟨W, h⟩ else 1 / 2
  have hτI : ∀ h W, W ∈ Ioc (0 : ℝ) R → τ h W ∈ Icc ε (1 - ε) := fun h W hW => by
    simp only [τ, dite_eq_left hW]; exact (hσ _).1
  have hτA : Adm R τ := fun h W hW => Icc_sub hS.pos (hτI h W hW)
  have hτσ : ∀ h (x : X R), τ h x.1 = σ x := fun h x => by simp only [τ, dite_eq_left x.2]
  refine ⟨τ, hτA, hτI, ?_⟩
  have h1 : Tendsto (fun n => JU β (Lr p ρ) p ρ n τ W0.1) atTop (𝓝 (vstar Hy W0)) :=
    (greedy_tendsto Hy hσ W0).congr fun n =>
      (JU_eq_J S hS.pos hS.half (fun x => (hσ x).1) n τ hτσ W0).symm
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => β ^ n * (n * Real.log (ε * (2 - R) * ρl) + Real.log W0.1)) atTop
        (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (n : ℝ) * β ^ n) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1
      have b := (a.mul_const (Real.log (ε * (2 - R) * ρl))).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log W0.1))
      simp only [zero_mul, add_zero] at b
      exact b.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 (pow_log_tendsto hβ0.le hβ1 (Real.log R))
      (fun n => EL_lower S hβ0.le hρl0 hρl hS.pos n τ hτI W0.1 W0.2)
      (fun n => (ET_le_EL S hβ0.le n τ hτA W0.1 W0.2).2)
  have hlim := h1.add ((tendsto_const_nhds (x := Real.log W0.1)).sub hEL |>.div_const (1 - β))
  simp only [sub_zero] at hlim
  unfold V
  exact hlim.congr fun n => (JL_eq S hβ1 n τ hτA W0.1 W0.2).symm

end LogShockR

end

#print axioms LogShockR.bell_all
#print axioms LogShockR.policy_optimal
#print axioms LogShockR.greedy_value
